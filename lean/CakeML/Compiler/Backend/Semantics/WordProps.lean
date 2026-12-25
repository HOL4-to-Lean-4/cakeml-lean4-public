import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Basis.Pure.Mllist
import CakeML.Aux.M12PartC.ShiftMax
import CakeML.Aux.M12PartC.Swap
import CakeML.Aux.M12PartC.Locals
import CakeML.Aux.M12PartC.Small
import CakeML.Aux.M12PartC.TwinUse
import CakeML.Aux.M12PartC.Perm

open Classical
noncomputable section
namespace Aux.M12PartC

theorem get_vars_congr {α C F : Type} (xs : List Nat) (s t : wordSem.state α C F)
    (h : s.locals = t.locals) : wordSem.get_vars xs s = wordSem.get_vars xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [wordSem.get_vars, wordSem.get_var, h, ih]

theorem stack_cons {α : Type} (f : wordSem.stack_frame α)
    (xs : List (wordSem.stack_frame α)) :
    wordSem.stack_size (f :: xs) =
      HOL.OPTION_MAP2 Nat.add (wordSem.stack_size_frame f) (wordSem.stack_size xs) := by
  change (match wordSem.stack_size_frame f, wordSem.stack_size xs with
    | some a, some b => some (a + b)
    | _, _ => none) = _
  cases wordSem.stack_size_frame f <;> cases wordSem.stack_size xs <;> rfl

theorem pair_lists_eq {α β : Type} (l l' : List (α × β)) :
    l.map Prod.fst = l'.map Prod.fst → l.map Prod.snd = l'.map Prod.snd → l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons p ps ih =>
      cases l' with
      | nil => simp
      | cons q qs =>
          intro hfst hsnd
          rcases p with ⟨a,b⟩
          rcases q with ⟨c,d⟩
          simp only [List.map_cons, List.cons.injEq] at hfst hsnd
          rcases hfst with ⟨rfl, hft⟩
          rcases hsnd with ⟨rfl, hst⟩
          congr 1
          exact ih qs hft hst

end Aux.M12PartC

namespace wordProps
open HOL wordLang wordSem wordConvs stackLang

/- HOL4: epoch_append tr1 tr2 = FRONT tr1 ++ [LAST tr1 ++ HD tr2] ++ TL tr2 -/
def epoch_append {α : Type} (tr1 tr2 : List (List α)) : List (List α) :=
  HOL.FRONT tr1 ++ [HOL.LAST tr1 ++ HOL.HD tr2] ++ HOL.TL tr2

/- HOL4:
  (ptr_eq_trace (PtrEq dst v1 v2 t f) (s:('a,'c,'ffi) wordSem$state) =
     case (get_var v1 s, get_var v2 s) of
     | (SOME (Word w1), SOME (Word w2)) => [[w1 = w2]]
     | _ => [[]]) ∧
  (ptr_eq_trace (Install ptr len cptr dptr dlen names) s =
     case evaluate (Install ptr len cptr dptr dlen names, s) of
     | (NONE,_) => [[];[]]
     | _ => [[]]) ∧
  (ptr_eq_trace (MustTerminate p) s =
     if s.termdep = 0 then [[]]
     else
       ptr_eq_trace p (s with <| clock := MustTerminate_limit (:'a);
                                 termdep := s.termdep - 1 |>)) ∧
  (ptr_eq_trace (Seq c1 c2) s =
     let (res,s1) = evaluate (c1,s) in
       if res = NONE then epoch_append (ptr_eq_trace c1 s) (ptr_eq_trace c2 s1)
       else ptr_eq_trace c1 s) ∧
  (ptr_eq_trace (If cmp r1 ri c1 c2) s =
     case (get_var r1 s, get_var_imm ri s) of
     | (SOME x, SOME y) =>
         (case word_cmp cmp x y of
          | SOME T => ptr_eq_trace c1 s
          | SOME F => ptr_eq_trace c2 s
          | NONE => [[]])
     | _ => [[]]) ∧
  (ptr_eq_trace (Loop names c exit_names) s =
     case cut_state (names,LN) s of
     | NONE => [[]]
     | SOME s0 =>
         (let (res,s1) = evaluate (c,s0) in
            if cont_loop res ∧ s1.clock ≠ 0 then
              epoch_append (ptr_eq_trace c s0)
                (ptr_eq_trace (STOP (Loop names c exit_names)) (dec_clock s1))
            else ptr_eq_trace c s0)) ∧
  (ptr_eq_trace (Call ret dest args handler) s =
     case get_vars args s of
     | NONE => [[]]
     | SOME xs =>
       if bad_dest_args dest args then [[]]
       else
         (case find_code dest (add_ret_loc ret xs) s.code s.stack_size of
          | NONE => [[]]
          | SOME (args1,prog1,ss) =>
            (case ret of
             | NONE =>
                 (if handler = NONE ∧ s.clock ≠ 0 then
                    ptr_eq_trace prog1 (call_env args1 ss (dec_clock s))
                  else [[]])
             | SOME (n,names,ret_handler,l1,l2) =>
                 if domain (FST names) = {} ∨ ¬ALL_DISTINCT n then [[]]
                 else
                   (case cut_envs names s.locals of
                    | NONE => [[]]
                    | SOME envs =>
                      if s.clock = 0 then [[]]
                      else
                        (let s0 = call_env args1 ss
                                    (push_env envs handler (dec_clock s)) in
                         let b1 = ptr_eq_trace prog1 s0 in
                           case evaluate (prog1,s0) of
                           | (SOME (Result x ys),s2) =>
                               (if x ≠ Loc l1 l2 ∨ LENGTH ys ≠ LENGTH n then b1
                                else
                                  case pop_env s2 of
                                  | NONE => b1
                                  | SOME s1 =>
                                    if domain s1.locals =
                                       domain (FST envs) ∪ domain (SND envs)
                                    then
                                      epoch_append b1
                                        (ptr_eq_trace ret_handler
                                           (set_vars n ys s1))
                                    else b1)
                           | (SOME (Exception x y),s2) =>
                               (case handler of
                                | NONE => b1
                                | SOME (n',h,l1',l2') =>
                                  if x ≠ Loc l1' l2' ∨
                                     domain s2.locals ≠
                                     domain (FST envs) ∪ domain (SND envs)
                                  then b1
                                  else
                                    epoch_append b1
                                      (ptr_eq_trace h (set_var n' y s2)))
                           | _ => b1))))) ∧
  (ptr_eq_trace prog s = [[]]) -/
def ptr_eq_trace {α C F : Type} (p : wordLang.prog) (s : wordSem.state α C F) : List (List Prop) :=
  let next := fun (q : wordLang.prog) (t : wordSem.state α C F) =>
    if h : t.termdep < s.termdep ∨ t.termdep = s.termdep ∧
        (t.clock < s.clock ∨ t.clock = s.clock ∧ wordLang.prog_size q < wordLang.prog_size p) then
      ptr_eq_trace q t
    else [[]]
  match p with
  | .PtrEq _ v1 v2 _ _ =>
      match get_var v1 s, get_var v2 s with
      | some (.Word w1), some (.Word w2) => [[w1 = w2]]
      | _, _ => [[]]
  | .Install ptr len cptr dptr dlen names =>
      match evaluate (.Install ptr len cptr dptr dlen names,s) with
      | (none,_) => [[],[]]
      | _ => [[]]
  | .MustTerminate q =>
      if s.termdep = 0 then [[]] else
      next q {s with clock := MustTerminate_limit α, termdep := s.termdep - 1}
  | .Seq c1 c2 =>
      let (res,s1) := evaluate (c1,s)
      if res = none then epoch_append (next c1 s) (next c2 s1) else next c1 s
  | .If cmp r1 ri c1 c2 =>
      match get_var r1 s, get_var_imm ri s with
      | some x, some y =>
          match word_cmp cmp x y with
          | some b => if b then next c1 s else next c2 s
          | none => [[]]
      | _, _ => [[]]
  | .Loop names c exit_names =>
      match cut_state (names,HOL.LN) s with
      | none => [[]]
      | some s0 =>
          let (res,s1) := evaluate (c,s0)
          if cont_loop res ∧ s1.clock ≠ 0 then
            epoch_append (next c s0) (next (.Loop names c exit_names) (dec_clock s1))
          else next c s0
  | .Call ret dest args handler =>
      match get_vars args s with
      | none => [[]]
      | some xs =>
          if bad_dest_args dest args then [[]] else
          match find_code dest (add_ret_loc ret xs) s.code s.stack_size with
          | none => [[]]
          | some (args1,prog1,ss) =>
              match ret with
              | none =>
                  if handler = none ∧ s.clock ≠ 0 then
                    next prog1 (call_env args1 ss (dec_clock s))
                  else [[]]
              | some (n,names,ret_handler,l1,l2) =>
                  if sptree.domain names.1 = HOL.EMPTY ∨ ¬HOL.ALL_DISTINCT n then [[]] else
                  match cut_envs names s.locals with
                  | none => [[]]
                  | some envs =>
                      if s.clock = 0 then [[]] else
                      let s0 := call_env args1 ss (push_env envs handler (dec_clock s))
                      let b1 := next prog1 s0
                      match evaluate (prog1,s0) with
                      | (some (.Result x ys),s2) =>
                          if x ≠ .Loc l1 l2 ∨ ys.length ≠ n.length then b1 else
                          match pop_env s2 with
                          | none => b1
                          | some s1 =>
                              if sptree.domain s1.locals =
                                  HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
                                epoch_append b1 (next ret_handler (set_vars n ys s1))
                              else b1
                      | (some (.Exception x y),s2) =>
                          match handler with
                          | none => b1
                          | some (n',h,l1',l2') =>
                              if x ≠ .Loc l1' l2' ∨ sptree.domain s2.locals ≠
                                  HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then b1
                              else epoch_append b1 (next h (set_var n' y s2))
                      | _ => b1
  | _ => [[]]
termination_by (s.termdep, s.clock, wordLang.prog_size p)
decreasing_by
  simp_wf
  simp_all [Prod.lex_def] <;> omega

/- HOL4:
  drop_trace [] po = po ∧
  drop_trace (bs::tr) po =
    if tr = [] then (0 =+ shift_seq (LENGTH bs) (po 0)) po
    else drop_trace tr (shift_seq 1 po) -/
def drop_trace {α β : Type} : List (List α) → (Nat → Nat → β) → (Nat → Nat → β)
  | [], po => po
  | bs :: tr, po =>
      if tr = [] then (fun e k => if e = 0 then po 0 (k + bs.length) else po e k)
      else drop_trace tr (fun e k => po (e + 1) k)

/- HOL4: epoch_prefix tr e a ⇔ e < LENGTH tr ⇒ ∀k. k < LENGTH (EL e tr) ⇒ EL k (EL e tr) = a k -/
def epoch_prefix {α : Type} (tr : List (List α)) (e : Nat) (a : Nat → α) : Prop :=
  e < tr.length → ∀ k, k < (tr[e]!).length → (tr[e]?.bind (fun xs => xs[k]?)) = some (a k)
/- HOL4: trace_agrees tr po ⇔ ∀e. epoch_prefix tr e (po e) -/
def trace_agrees {α : Type} (tr : List (List α)) (po : Nat → Nat → α) : Prop := ∀ e, epoch_prefix tr e (po e)

/- HOL4: ptr_eq_trace_prefix tr1 tr2 ⇔
    LENGTH tr1 ≤ LENGTH tr2 ∧
    (∀e. e + 1 < LENGTH tr1 ⇒ EL e tr2 = EL e tr1) ∧
    (tr1 ≠ [] ⇒ LAST tr1 ≼ EL (LENGTH tr1 - 1) tr2) -/
def ptr_eq_trace_prefix {α : Type} (tr1 tr2 : List (List α)) : Prop :=
  tr1.length ≤ tr2.length ∧
  (∀ e, e + 1 < tr1.length → HOL.EL e tr2 = HOL.EL e tr1) ∧
  (tr1 ≠ [] → HOL.isPREFIX (HOL.LAST tr1) (HOL.EL (tr1.length - 1) tr2))

/- HOL4: epoch_limit t start i =
    @a. ∀k. epoch_prefix
              (ptr_eq_trace (Call NONE (SOME start) [0] NONE) (t with clock := k))
              i a -/
def epoch_limit {α C F : Type} (t : wordSem.state α C F) (start i : Nat) : Nat → Prop :=
  HOL.SELECT (fun a => ∀ k, epoch_prefix
    (ptr_eq_trace (.Call none (some start) [0] none) {t with clock := k}) i a)

/- HOL4: ptr_eq_pad es = (λi. if i < LENGTH es then EL i es else K F) -/
def ptr_eq_pad {α : Type} (es : List (α → Prop)) : Nat → α → Prop :=
  fun i => if i < es.length then HOL.EL i es else fun _ => False

/- HOL4: ptr_eq_epochs Syn wst start 0 = [] ∧
  ptr_eq_epochs Syn wst start (SUC i) =
    (let es = ptr_eq_epochs Syn wst start i in
       es ++ [epoch_limit (wst (Syn (ptr_eq_pad es))) start i]) -/
def ptr_eq_epochs {α C F D : Type} (syn : (Nat → Nat → Prop) → D) (wst : D → wordSem.state α C F) (start : Nat) : Nat → List (Nat → Prop)
  | 0 => []
  | n + 1 => let es := ptr_eq_epochs syn wst start n; es ++ [epoch_limit (wst (syn (ptr_eq_pad es))) start n]

/- HOL4: ptr_eq_fix Syn wst start = (λi. EL i (ptr_eq_epochs Syn wst start (SUC i))) -/
def ptr_eq_fix {α C F D : Type} (syn : (Nat → Nat → Prop) → D) (wst : D → wordSem.state α C F) (start : Nat) : Nat → Nat → Prop :=
  fun i => HOL.EL i (ptr_eq_epochs syn wst start (i+1))

/- HOL4:
  (s_frame_val_eq (StackFrame n ls1 ls NONE) (StackFrame n' ls1' ls' NONE) ⇔
     MAP SND ls = MAP SND ls' ∧ n = n') ∧
  (s_frame_val_eq (StackFrame n ls1 ls (SOME y)) (StackFrame n' ls1' ls' (SOME y')) ⇔
     MAP SND ls = MAP SND ls' ∧ y = y' ∧ n = n') ∧
  (s_frame_val_eq _ _ = F) -/
def s_frame_val_eq {α : Type} : stack_frame α → stack_frame α → Prop
  | .StackFrame n _ l h, .StackFrame n' _ l' h' => l.map Prod.snd = l'.map Prod.snd ∧ n = n' ∧ h = h'
/- HOL4:
  (s_val_eq [] [] = T) /\
  (s_val_eq (x::xs) (y::ys) = (s_val_eq xs ys /\
                                    s_frame_val_eq x y)) /\
  (s_val_eq _ _ = F) -/
def s_val_eq {α : Type} : List (stack_frame α) → List (stack_frame α) → Prop
  | [], [] => True
  | x::xs, y::ys => s_frame_val_eq x y ∧ s_val_eq xs ys
  | _, _ => False
/- HOL4:
  (s_frame_key_eq (StackFrame n ls0 ls NONE) (StackFrame n' ls0' ls' NONE)
     <=> MAP FST ls = MAP FST ls' /\ ls0 = ls0' /\  n=n') /\
  (s_frame_key_eq (StackFrame n ls0 ls (SOME y)) (StackFrame n' ls0' ls' (SOME y'))
     <=> MAP FST ls = MAP FST ls' /\ y=y' /\ ls0 = ls0' /\ n=n') /\
  (s_frame_key_eq _ _ = F) -/
def s_frame_key_eq {α : Type} : stack_frame α → stack_frame α → Prop
  | .StackFrame n l0 l h, .StackFrame n' l0' l' h' => l.map Prod.fst = l'.map Prod.fst ∧ l0 = l0' ∧ n = n' ∧ h = h'
/- HOL4:
  (s_key_eq [] [] = T) /\
  (s_key_eq (x::xs) (y::ys) = (s_key_eq xs ys /\
                                    s_frame_key_eq x y)) /\
  (s_key_eq _ _ = F) -/
def s_key_eq {α : Type} : List (stack_frame α) → List (stack_frame α) → Prop
  | [], [] => True
  | x::xs, y::ys => s_frame_key_eq x y ∧ s_key_eq xs ys
  | _, _ => False

/- HOL4: locals_rel temp (s:'a word_loc num_map) t ⇔ (∀x. x < temp ⇒ lookup x s = lookup x t) -/
def locals_rel {α : Type} (temp : Nat) (s t : HOL.num_map (word_loc α)) : Prop := ∀ x, x < temp → sptree.lookup x s = sptree.lookup x t

/- HOL4: inc_clock n t = t with clock := t.clock + n -/
def inc_clock {α C F : Type} (n : Nat) (t : wordSem.state α C F) := { t with clock := t.clock + n }

/- HOL4: gc_fun_ok f =
    !wl m d s wl1 m1 s1.
      Handler IN FDOM s /\ f (wl,m,d,s \\ Handler) = SOME (wl1,m1,s1) ==>
      LENGTH wl = LENGTH wl1 /\ Handler NOTIN FDOM s1 /\
      f (wl,m,d,s) = SOME (wl1,m1,s1 |+ (Handler,s ' Handler)) -/
def gc_fun_ok {α : Type} (f : gc_fun_type α store_name) : Prop :=
  ∀ wl m d s wl1 m1 s1, HOL.FDOM s store_name.Handler → f (wl,m,d,HOL.fdomsub s store_name.Handler) = some (wl1,m1,s1) →
    wl.length = wl1.length ∧ ¬ HOL.FDOM s1 store_name.Handler ∧ f (wl,m,d,s) = some (wl1,m1,HOL.FUPDATE s1 (store_name.Handler, HOL.FAPPLY s store_name.Handler))
/- HOL4: code_ptr_eq_free ns code ⇔ ∀n. n ∈ ns ⇒ ∃a p md. lookup n code = SOME(a,p,md) ∧ ptr_eq_free ns p -/
def code_ptr_eq_free (ns : HOL.set Nat) (code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop :=
  ∀ n, ns n → ∃ a p md, sptree.lookup n code = some (a,p,md) ∧ ptr_eq_free ns p
/- HOL4: no_alloc_code code ⇔ ∀k n p md. lookup k code = SOME (n,p,md) ⇒ no_alloc p -/
def no_alloc_code (code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop := ∀ k n p md, sptree.lookup k code = some (n,p,md) → no_alloc p
/- HOL4: no_install_code code ⇔ ∀k n p md. lookup k code = SOME (n,p,md) ⇒ no_install p -/
def no_install_code (code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop := ∀ k n p md, sptree.lookup k code = some (n,p,md) → no_install p
/- HOL4: no_mt_code code ⇔ ∀k n p md. lookup k code = SOME (n,p,md) ⇒ no_mt p -/
def no_mt_code (code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop := ∀ k n p md, sptree.lookup k code = some (n,p,md) → no_mt p

/- HOL4: Overload PERM_STACK = “λs1 s2. case (s1,s2) of
                                 (StackFrame ss l env h,StackFrame ss' l' env' h') =>
                                   ss = ss' ∧ h = h' ∧ l = l'∧  PERM env env' ∧ ALL_DISTINCT (MAP FST env)” -/
def PERM_STACK {α : Type} (s1 s2 : stack_frame α) : Prop :=
  match s1, s2 with
  | .StackFrame ss l env h, .StackFrame ss' l' env' h' =>
      ss = ss' ∧ h = h' ∧ l = l' ∧ HOL.PERM env env' ∧ HOL.ALL_DISTINCT (env.map Prod.fst)

/- HOL4: domain (fromAList (toAList l)) = domain l -/
theorem domain_fromAList_toAList {α : Type} (l : HOL.spt α) :
  sptree.domain (sptree.fromAList (sptree.toAList l)) = sptree.domain l := by
  apply Aux.set_ext
  intro k
  change (sptree.domain (sptree.fromAList (sptree.toAList l)) k ↔ sptree.domain l k)
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp h
    rw [Aux.lookup_fromAList] at hv
    have hm := (misc.ALOOKUP_EXISTS_IFF (sptree.toAList l) k).mp ⟨v, hv⟩
    obtain ⟨v0, hmem⟩ := hm
    exact (misc.toAList_domain l k).mp (List.mem_map.mpr ⟨(k,v0), hmem, rfl⟩)
  · intro hk
    apply (Aux.domain_iff _ _).mpr
    rw [Aux.lookup_fromAList]
    have hfst := (misc.toAList_domain l k).mpr hk
    obtain ⟨⟨k',v⟩, hm, heq⟩ := List.mem_map.mp hfst
    have : k' = k := by simpa using heq
    subst k'
    obtain ⟨v', hv⟩ := (misc.ALOOKUP_EXISTS_IFF (sptree.toAList l) k).mpr ⟨v, by simpa using hm⟩
    exact ⟨v', hv⟩

/- HOL4: ∀ls x f. MEM x (list_rearrange f ls) ⇔ MEM x ls -/
theorem mem_list_rearrange {α : Type} [Nonempty α] (ls : List α) (x : α) (f : Nat → Nat) :
  x ∈ wordSem.list_rearrange f ls ↔ x ∈ ls :=
  (Aux.M12PartC.list_rearrange_perm f ls).mem_iff

/- HOL4: ∀f xs. ALL_DISTINCT xs ⇒ PERM xs (list_rearrange f xs) -/
theorem PERM_list_rearrange {α : Type} [Nonempty α] (f : Nat → Nat) (xs : List α) :
  HOL.ALL_DISTINCT xs → HOL.PERM xs (wordSem.list_rearrange f xs) :=
  fun _ => (Aux.PERM_iff _ _).2 (Aux.M12PartC.list_rearrange_perm f xs).symm

/- HOL4: ∀xs ys. PERM xs ys ⇒ ALL_DISTINCT (MAP f xs) ⇒ ALL_DISTINCT (MAP f ys) ∧ ∀x. MEM x ys ⇔ MEM x xs -/
theorem PERM_ALL_DISTINCT_MAP {α β : Type} (f : α → β) (xs ys : List α) :
  HOL.PERM xs ys → HOL.ALL_DISTINCT (xs.map f) →
    HOL.ALL_DISTINCT (ys.map f) ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  intro hperm hdistinct
  have hp : xs.Perm ys := (Aux.PERM_iff xs ys).mp hperm
  have hmap : (xs.map f).Perm (ys.map f) := hp.map f
  constructor
  · exact (Aux.ALL_DISTINCT_iff _).2 (hmap.nodup_iff.mp ((Aux.ALL_DISTINCT_iff _).mp hdistinct))
  · intro x
    exact hp.mem_iff.symm

/- HOL4: ALL_DISTINCT (MAP FST xs) /\ MEM (x,y) xs ==> ALOOKUP xs x = SOME y -/
theorem ALL_DISTINCT_MEM_IMP_ALOOKUP_SOME {α β : Type} (xs : List (α × β)) (x : α) (y : β) :
  HOL.ALL_DISTINCT (xs.map Prod.fst) ∧ (x,y) ∈ xs → HOL.ALOOKUP xs x = some y := by
  rintro ⟨hd, hm⟩
  exact (misc.MEM_ALOOKUP xs x y hd).mp hm

/- HOL4: ((f ## g) p = (a,b) ⇔ ∃x y. p = (x,y) ∧ f x = a ∧ g y = b) -/
theorem PAIR_MAP_EQ_PAIR {α β γ δ : Type} (f : α → γ) (g : β → δ) (p : α × β) (a : γ) (b : δ) :
  HOL.PAIR_MAP f g p = (a,b) ↔ ∃ x y, p = (x,y) ∧ f x = a ∧ g y = b := by
  rcases p with ⟨x, y⟩
  constructor
  · intro h
    exact ⟨x, y, rfl, Prod.mk.inj h |>.1, Prod.mk.inj h |>.2⟩
  · rintro ⟨x', y', hxy, hx, hy⟩
    cases hxy
    exact Prod.ext hx hy

/- HOL4: option_CASE (OPTION_MAP f a) e g = case a of NONE => e | SOME x => g (f x) -/
theorem OPTION_CASE_OPTION_MAP {α β γ : Type} (f : α → β) (a : Option α) (e : γ) (g : β → γ) :
  (match HOL.OPTION_MAP f a with | none => e | some x => g x) =
    (match a with | none => e | some x => g (f x)) := by
  cases a <;> rfl

/- HOL4: (case x of NONE => NONE | SOME x => SOME (f x)) = OPTION_MAP f x -/
theorem OPTION_CASE_MAP {α β : Type} (f : α → β) (x : Option α) :
  (match x with | none => none | some x => some (f x)) = HOL.OPTION_MAP f x := by
  cases x <;> rfl

/- HOL4: state_const as saved -/
theorem state_const {α C F : Type} (s : wordSem.state α C F) (l l' : HOL.num_map (word_loc α))
    (p p' : Nat → Nat → Nat) (clk clk' : Nat) (xs xs' : List (stack_frame α)) :
  (({s with locals := l} = {s with locals := l'}) ↔ l = l') ∧
  (({s with permute := p} = {s with permute := p'}) ↔ p = p') ∧
  (({s with clock := clk} = {s with clock := clk'}) ↔ clk = clk') ∧
  (({s with stack := xs} = {s with stack := xs'}) ↔ xs = xs') := by
  constructor
  · exact ⟨fun h => congrArg state.locals h, fun h => h ▸ rfl⟩
  constructor
  · exact ⟨fun h => congrArg state.permute h, fun h => h ▸ rfl⟩
  constructor
  · exact ⟨fun h => congrArg state.clock h, fun h => h ▸ rfl⟩
  · exact ⟨fun h => congrArg state.stack h, fun h => h ▸ rfl⟩

/- HOL4: ∀x y. word_exp (x with clock := k) y = word_exp x y /\ ... -/
theorem word_exp_with_const {α C F : Type} (k : Nat) (xs : List (stack_frame α))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (termdep : Nat) (c : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (cc : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C)) :
    ∀ x y, word_exp ({x with clock := k} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with stack := xs} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with permute := perm} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with ptr_eq_oracle := po} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with ptr_eq_rel := prel} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with termdep := termdep} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with code := c} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with compile_oracle := co} : wordSem.state α C F) y = word_exp x y ∧
      word_exp ({x with compile := cc} : wordSem.state α C F) y = word_exp x y := by
  intro x y
  and_intros <;> (apply Aux.M12PartC.word_exp_congr <;> rfl)

/- HOL4: s with <|locals := l; clock := s.clock|> = s with locals := l -/
theorem with_locals_same_clock {α C F : Type} (s : wordSem.state α C F) (l : HOL.num_map (word_loc α)) :
  {s with locals := l, clock := s.clock} = {s with locals := l} := by
  rfl

/- HOL4: word_cmp cmp (Word c) (Word c') = SOME (word_cmp cmp c c') -/
theorem word_cmp_Word_Word {α : Type} (cmp : asm.cmp) (c c' : HOL.word α) :
  word_cmp cmp (.Word c) (.Word c') = some (asm.word_cmp cmp c c') := by
  cases cmp <;> rfl

end wordProps
namespace wordProps
open HOL wordLang wordSem wordConvs stackLang
/- HOL4:
  (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (word_loc_CASE x f f0 = v ⇔ (∃c. x = Word c ∧ f c = v) ∨ ∃n n0. x = Loc n n0 ∧ f0 n n0 = v) ∧
  (inst_CASE x v f f0 f1 f2 = v' ⇔
   x = Skip ∧ v = v' ∨ (∃n i. x = Const n i ∧ f n i = v') ∨ (∃a. x = Arith a ∧ f0 a = v') ∨
   (∃m n a. x = Mem m n a ∧ f1 m n a = v') ∨ ∃f'. x = FP f' ∧ f2 f' = v') ∧
  (arith_CASE x f f0 f1 f2 f3 f4 f5 f6 f7 f8 = v ⇔
   (∃b n n0 r. x = Binop b n n0 r ∧ f b n n0 r = v) ∨ (∃s n n0 r. x = Shift s n n0 r ∧ f0 s n n0 r = v) ∨
   (∃n n0 n1. x = Div n n0 n1 ∧ f1 n n0 n1 = v) ∨ (∃n n0 n1 n2. x = LongMul n n0 n1 n2 ∧ f2 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2 n3. x = LongDiv n n0 n1 n2 n3 ∧ f3 n n0 n1 n2 n3 = v) ∨
   (∃n n0 n1 n2. x = AddCarry n n0 n1 n2 ∧ f4 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2. x = AddOverflow n n0 n1 n2 ∧ f5 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2. x = SubOverflow n n0 n1 n2 ∧ f6 n n0 n1 n2 = v) ∨
   (∃n n0 n1 n2. x = IMul n n0 n1 n2 ∧ f7 n n0 n1 n2 = v) ∨ ∃n n0 n1 n2. x = IDiv n n0 n1 n2 ∧ f8 n n0 n1 n2 = v) ∧
  (addr_CASE x f = v ⇔ ∃n i. x = Addr n i ∧ f n i = v) ∧
  ((case x of Load => v0 | Load8 => v1 | Load16 => v2 | Load32 => v3 |
      Store => v4 | Store8 => v5 | Store16 => v6 | Store32 => v7) = v ⇔
   x = Load ∧ v0 = v ∨ x = Load8 ∧ v1 = v ∨ x = Load16 ∧ v2 = v ∨ x = Load32 ∧ v3 = v ∨ x = Store ∧ v4 = v ∨
   x = Store8 ∧ v5 = v ∨ x = Store16 ∧ v6 = v ∨ x = Store32 ∧ v7 = v) ∧
  (result_CASE x f f0 f1 f2 v v0 f3 v1 = v' ⇔
   (∃w l. x = Result w l ∧ f w l = v') ∨ (∃w w0. x = Exception w w0 ∧ f0 w w0 = v') ∨ (∃n. x = Break n ∧ f1 n = v') ∨
   (∃n. x = Continue n ∧ f2 n = v') ∨ x = TimeOut ∧ v = v' ∨ x = NotEnoughSpace ∧ v0 = v' ∨
   (∃f'. x = FinalFFI f' ∧ f3 f' = v') ∨ x = Error ∧ v1 = v') ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v)
-/
theorem case_eq_thms {α β γ φ ω : Type} :
    (∀ (p : β × γ) (f : β → γ → α) v,
      (match p with | (x,y) => f x y) = v ↔ ∃ x y, p = (x,y) ∧ f x y = v) ∧
    (∀ (x : Prop) (t1 t2 v : α),
      (if x then t1 else t2) = v ↔ ((x ↔ True) ∧ t1 = v) ∨ ((x ↔ False) ∧ t2 = v)) ∧
    (∀ (x : Option α) (v : β) (f : α → β) v',
      (match x with | none => v | some a => f a) = v' ↔
        (x = none ∧ v = v') ∨ ∃ a, x = some a ∧ f a = v') ∧
    (∀ (x : List α) (v : β) (f : α → List α → β) v',
      (match x with | [] => v | a::l => f a l) = v' ↔
        (x = [] ∧ v = v') ∨ ∃ a l, x = a::l ∧ f a l = v') ∧
    (∀ (x : word_loc ω) (f : word ω → α) (f0 : Nat → Nat → α) v,
      (match x with | .Word c => f c | .Loc n n0 => f0 n n0) = v ↔
        (∃ c, x = .Word c ∧ f c = v) ∨ ∃ n n0, x = .Loc n n0 ∧ f0 n n0 = v) ∧
    (∀ (x : asm.inst) (v : α) (f : Nat → Int → α) (f0 : asm.arith → α)
        (f1 : asm.memop → Nat → asm.addr → α) (f2 : asm.fp → α) v',
      (match x with
        | .Skip => v | .Const n i => f n i | .Arith a => f0 a
        | .Mem m n a => f1 m n a | .FP f' => f2 f') = v' ↔
      (x = .Skip ∧ v = v') ∨ (∃ n i, x = .Const n i ∧ f n i = v') ∨
        (∃ a, x = .Arith a ∧ f0 a = v') ∨ (∃ m n a, x = .Mem m n a ∧ f1 m n a = v') ∨
        ∃ f', x = .FP f' ∧ f2 f' = v') ∧
    (∀ (x : asm.arith) (f : asm.binop → Nat → Nat → asm.reg_imm → α)
        (f0 : ast.shift → Nat → Nat → asm.reg_imm → α) (f1 : Nat → Nat → Nat → α)
        (f2 : Nat → Nat → Nat → Nat → α) (f3 : Nat → Nat → Nat → Nat → Nat → α)
        (f4 f5 f6 f7 f8 : Nat → Nat → Nat → Nat → α) v,
      (match x with
        | .Binop b n n0 r => f b n n0 r | .Shift s n n0 r => f0 s n n0 r
        | .Div n n0 n1 => f1 n n0 n1 | .LongMul n n0 n1 n2 => f2 n n0 n1 n2
        | .LongDiv n n0 n1 n2 n3 => f3 n n0 n1 n2 n3 | .AddCarry n n0 n1 n2 => f4 n n0 n1 n2
        | .AddOverflow n n0 n1 n2 => f5 n n0 n1 n2 | .SubOverflow n n0 n1 n2 => f6 n n0 n1 n2
        | .IMul n n0 n1 n2 => f7 n n0 n1 n2 | .IDiv n n0 n1 n2 => f8 n n0 n1 n2) = v ↔
      (∃ b n n0 r, x = .Binop b n n0 r ∧ f b n n0 r = v) ∨
        (∃ s n n0 r, x = .Shift s n n0 r ∧ f0 s n n0 r = v) ∨
        (∃ n n0 n1, x = .Div n n0 n1 ∧ f1 n n0 n1 = v) ∨
        (∃ n n0 n1 n2, x = .LongMul n n0 n1 n2 ∧ f2 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2 n3, x = .LongDiv n n0 n1 n2 n3 ∧ f3 n n0 n1 n2 n3 = v) ∨
        (∃ n n0 n1 n2, x = .AddCarry n n0 n1 n2 ∧ f4 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2, x = .AddOverflow n n0 n1 n2 ∧ f5 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2, x = .SubOverflow n n0 n1 n2 ∧ f6 n n0 n1 n2 = v) ∨
        (∃ n n0 n1 n2, x = .IMul n n0 n1 n2 ∧ f7 n n0 n1 n2 = v) ∨
        ∃ n n0 n1 n2, x = .IDiv n n0 n1 n2 ∧ f8 n n0 n1 n2 = v) ∧
    (∀ (x : asm.addr) (f : Nat → Int → α) v,
      (match x with | .Addr n i => f n i) = v ↔ ∃ n i, x = .Addr n i ∧ f n i = v) ∧
    (∀ (x : asm.memop) (v0 v1 v2 v3 v4 v5 v6 v7 v : α),
      (match x with
        | .Load => v0 | .Load8 => v1 | .Load16 => v2 | .Load32 => v3
        | .Store => v4 | .Store8 => v5 | .Store16 => v6 | .Store32 => v7) = v ↔
      (x = .Load ∧ v0 = v) ∨ (x = .Load8 ∧ v1 = v) ∨ (x = .Load16 ∧ v2 = v) ∨
        (x = .Load32 ∧ v3 = v) ∨ (x = .Store ∧ v4 = v) ∨ (x = .Store8 ∧ v5 = v) ∨
        (x = .Store16 ∧ v6 = v) ∨ (x = .Store32 ∧ v7 = v)) ∧
    (∀ (x : wordSem.result α) (f : word_loc α → List (word_loc α) → β)
        (f0 : word_loc α → word_loc α → β) (f1 f2 : Nat → β) (v v0 : β)
        (f3 : ffi.final_event → β) (v1 v' : β),
      (match x with
        | .Result w l => f w l | .Exception w w0 => f0 w w0
        | .Break n => f1 n | .Continue n => f2 n | .TimeOut => v | .NotEnoughSpace => v0
        | .FinalFFI f' => f3 f' | .Error => v1) = v' ↔
      (∃ w l, x = .Result w l ∧ f w l = v') ∨ (∃ w w0, x = .Exception w w0 ∧ f0 w w0 = v') ∨
        (∃ n, x = .Break n ∧ f1 n = v') ∨ (∃ n, x = .Continue n ∧ f2 n = v') ∨
        (x = .TimeOut ∧ v = v') ∨ (x = .NotEnoughSpace ∧ v0 = v') ∨
        (∃ f', x = .FinalFFI f' ∧ f3 f' = v') ∨ (x = .Error ∧ v1 = v')) ∧
    (∀ (x : ffi.ffi_result φ) (f : ffi.ffi_state φ → List word8 → α)
        (f0 : ffi.final_event → α) v,
      (match x with | .FFI_return f' l => f f' l | .FFI_final f' => f0 f') = v ↔
      (∃ f' l, x = .FFI_return f' l ∧ f f' l = v) ∨ ∃ f', x = .FFI_final f' ∧ f0 f' = v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p f v; cases p; simp [and_assoc]
  · intro x t1 t2 v; by_cases h : x <;> simp [h]
  · intro x v f v'; cases x <;> simp [and_assoc]
  · intro x v f v'; cases x <;> simp [and_assoc]
  · intro x f f0 v; cases x <;> simp [and_assoc]
  · intro x v f f0 f1 f2 v'; cases x <;> simp [and_assoc]
  · intro x f f0 f1 f2 f3 f4 f5 f6 f7 f8 v; cases x <;> simp [and_assoc]
  · intro x f v; cases x; simp [and_assoc]
  · intro x v0 v1 v2 v3 v4 v5 v6 v7 v; cases x <;> simp [and_assoc]
  · intro x f f0 f1 f2 v v0 f3 v1 v'; cases x <;> simp [and_assoc]
  · intro x f f0 v; cases x <;> simp [and_assoc]
/- HOL4: get_var x (y with locals_size := ls) = get_var x y ∧ get_var x (y with fp_regs := fp) = get_var x y ∧ get_var x (y with store := store) = get_var x y ∧ get_var x (y with stack := xs) = get_var x y ∧ get_var x (y with stack_limit := sl) = get_var x y ∧ get_var x (y with stack_max := sm) = get_var x y ∧ get_var x (y with stack_size := ssize) = get_var x y ∧ get_var x (y with memory := m) = get_var x y ∧ get_var x (y with mdomain := md) = get_var x y ∧ get_var x (y with sh_mdomain := smd) = get_var x y ∧ get_var x (y with permute := p) = get_var x y ∧ get_var x (y with ptr_eq_oracle := po) = get_var x y ∧ get_var x (y with ptr_eq_rel := prel) = get_var x y ∧ get_var x (y with compile := c) = get_var x y ∧ get_var x (y with compile_oracle := co) = get_var x y ∧ get_var x (y with code_buffer := cb) = get_var x y ∧ get_var x (y with data_buffer := db) = get_var x y ∧ get_var x (y with gc_fun := g) = get_var x y ∧ get_var x (y with handler := hd) = get_var x y ∧ get_var x (y with clock := clk) = get_var x y ∧ get_var x (y with termdep := tdep) = get_var x y ∧ get_var x (y with code := cd) = get_var x y ∧ get_var x (y with be := b) = get_var x y ∧ get_var x (y with ffi := ffi) = get_var x y -/
theorem get_var_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : Nat) (y : state α C F) : ∀ ls fp store xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  get_var x ({y with locals_size := ls}) = get_var x y ∧ get_var x ({y with fp_regs := fp}) = get_var x y ∧
  get_var x ({y with store := store}) = get_var x y ∧ get_var x ({y with stack := xs}) = get_var x y ∧
  get_var x ({y with stack_limit := sl}) = get_var x y ∧ get_var x ({y with stack_max := sm}) = get_var x y ∧
  get_var x ({y with stack_size := ssize}) = get_var x y ∧ get_var x ({y with memory := m}) = get_var x y ∧
  get_var x ({y with mdomain := md}) = get_var x y ∧ get_var x ({y with sh_mdomain := smd}) = get_var x y ∧
  get_var x ({y with permute := p}) = get_var x y ∧ get_var x ({y with ptr_eq_oracle := po}) = get_var x y ∧
  get_var x ({y with ptr_eq_rel := prel}) = get_var x y ∧ get_var x ({y with compile := c}) = get_var x y ∧
  get_var x ({y with compile_oracle := co}) = get_var x y ∧ get_var x ({y with code_buffer := cb}) = get_var x y ∧
  get_var x ({y with data_buffer := db}) = get_var x y ∧ get_var x ({y with gc_fun := g}) = get_var x y ∧
  get_var x ({y with handler := hd}) = get_var x y ∧ get_var x ({y with clock := clk}) = get_var x y ∧
  get_var x ({y with termdep := tdep}) = get_var x y ∧ get_var x ({y with code := cd}) = get_var x y ∧
  get_var x ({y with be := b}) = get_var x y ∧ get_var x ({y with ffi := ffi} : state α C G) = get_var x y := by
  intros; and_intros <;> rfl
/- HOL4: get_vars x (y with locals_size := ls) = get_vars x y ∧ get_vars x (y with fp_regs := fp) = get_vars x y ∧ get_vars x (y with store := store) = get_vars x y ∧ get_vars x (y with stack := xs) = get_vars x y ∧ get_vars x (y with stack_limit := sl) = get_vars x y ∧ get_vars x (y with stack_max := sm) = get_vars x y ∧ get_vars x (y with stack_size := ssize) = get_vars x y ∧ get_vars x (y with memory := m) = get_vars x y ∧ get_vars x (y with mdomain := md) = get_vars x y ∧ get_vars x (y with sh_mdomain := smd) = get_vars x y ∧ get_vars x (y with permute := p) = get_vars x y ∧ get_vars x (y with ptr_eq_oracle := po) = get_vars x y ∧ get_vars x (y with ptr_eq_rel := prel) = get_vars x y ∧ get_vars x (y with compile := c) = get_vars x y ∧ get_vars x (y with compile_oracle := co) = get_vars x y ∧ get_vars x (y with code_buffer := cb) = get_vars x y ∧ get_vars x (y with data_buffer := db) = get_vars x y ∧ get_vars x (y with gc_fun := g) = get_vars x y ∧ get_vars x (y with handler := hd) = get_vars x y ∧ get_vars x (y with clock := clk) = get_vars x y ∧ get_vars x (y with termdep := tdep) = get_vars x y ∧ get_vars x (y with code := cd) = get_vars x y ∧ get_vars x (y with be := b) = get_vars x y ∧ get_vars x (y with ffi := ffi) = get_vars x y -/
theorem get_vars_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : List Nat) (y : state α C F) : ∀ ls fp store xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  get_vars x ({y with locals_size := ls}) = get_vars x y ∧ get_vars x ({y with fp_regs := fp}) = get_vars x y ∧
  get_vars x ({y with store := store}) = get_vars x y ∧ get_vars x ({y with stack := xs}) = get_vars x y ∧
  get_vars x ({y with stack_limit := sl}) = get_vars x y ∧ get_vars x ({y with stack_max := sm}) = get_vars x y ∧
  get_vars x ({y with stack_size := ssize}) = get_vars x y ∧ get_vars x ({y with memory := m}) = get_vars x y ∧
  get_vars x ({y with mdomain := md}) = get_vars x y ∧ get_vars x ({y with sh_mdomain := smd}) = get_vars x y ∧
  get_vars x ({y with permute := p}) = get_vars x y ∧ get_vars x ({y with ptr_eq_oracle := po}) = get_vars x y ∧
  get_vars x ({y with ptr_eq_rel := prel}) = get_vars x y ∧ get_vars x ({y with compile := c}) = get_vars x y ∧
  get_vars x ({y with compile_oracle := co}) = get_vars x y ∧ get_vars x ({y with code_buffer := cb}) = get_vars x y ∧
  get_vars x ({y with data_buffer := db}) = get_vars x y ∧ get_vars x ({y with gc_fun := g}) = get_vars x y ∧
  get_vars x ({y with handler := hd}) = get_vars x y ∧ get_vars x ({y with clock := clk}) = get_vars x y ∧
  get_vars x ({y with termdep := tdep}) = get_vars x y ∧ get_vars x ({y with code := cd}) = get_vars x y ∧
  get_vars x ({y with be := b}) = get_vars x y ∧ get_vars x ({y with ffi := ffi} : state α C G) = get_vars x y := by
  intros; and_intros <;> (apply Aux.M12PartC.get_vars_congr2; rfl)
/- HOL4: (set_var x y z).locals_size = z.locals_size ∧ (set_var x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧ (set_var x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (set_var x y z).fp_regs = z.fp_regs ∧ (set_var x y z).store = z.store ∧ (set_var x y z).stack = z.stack ∧ (set_var x y z).stack_limit = z.stack_limit ∧ (set_var x y z).stack_max = z.stack_max ∧ (set_var x y z).stack_size = z.stack_size ∧ (set_var x y z).memory = z.memory ∧ (set_var x y z).mdomain = z.mdomain ∧ (set_var x y z).sh_mdomain = z.sh_mdomain ∧ (set_var x y z).permute = z.permute ∧ (set_var x y z).compile = z.compile ∧ (set_var x y z).compile_oracle = z.compile_oracle ∧ (set_var x y z).code_buffer = z.code_buffer ∧ (set_var x y z).data_buffer = z.data_buffer ∧ (set_var x y z).gc_fun = z.gc_fun ∧ (set_var x y z).handler = z.handler ∧ (set_var x y z).clock = z.clock ∧ (set_var x y z).termdep = z.termdep ∧ (set_var x y z).code = z.code ∧ ((set_var x y z).be ⇔ z.be) ∧ (set_var x y z).ffi = z.ffi -/
theorem set_var_const {α C F : Type} [Nonempty C] [Nonempty F] (x : Nat) (y : word_loc α) (z : state α C F) :
  (set_var x y z).locals_size = z.locals_size ∧ (set_var x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧
  (set_var x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (set_var x y z).fp_regs = z.fp_regs ∧ (set_var x y z).store = z.store ∧
  (set_var x y z).stack = z.stack ∧ (set_var x y z).stack_limit = z.stack_limit ∧ (set_var x y z).stack_max = z.stack_max ∧
  (set_var x y z).stack_size = z.stack_size ∧ (set_var x y z).memory = z.memory ∧ (set_var x y z).mdomain = z.mdomain ∧
  (set_var x y z).sh_mdomain = z.sh_mdomain ∧ (set_var x y z).permute = z.permute ∧ (set_var x y z).compile = z.compile ∧
  (set_var x y z).compile_oracle = z.compile_oracle ∧ (set_var x y z).code_buffer = z.code_buffer ∧
  (set_var x y z).data_buffer = z.data_buffer ∧ (set_var x y z).gc_fun = z.gc_fun ∧ (set_var x y z).handler = z.handler ∧
  (set_var x y z).clock = z.clock ∧ (set_var x y z).termdep = z.termdep ∧ (set_var x y z).code = z.code ∧
  ((set_var x y z).be ↔ z.be) ∧ (set_var x y z).ffi = z.ffi := by
  simp only [set_var, and_self, iff_self]
/- HOL4: set_var x y (z with locals_size := ls) = set_var x y z with locals_size := ls ∧ set_var x y (z with fp_regs := fp) = set_var x y z with fp_regs := fp ∧ set_var x y (z with store := store) = set_var x y z with store := store ∧ set_var x y (z with stack := xs) = set_var x y z with stack := xs ∧ set_var x y (z with stack_limit := sl) = set_var x y z with stack_limit := sl ∧ set_var x y (z with stack_max := sm) = set_var x y z with stack_max := sm ∧ set_var x y (z with stack_size := ssize) = set_var x y z with stack_size := ssize ∧ set_var x y (z with memory := m) = set_var x y z with memory := m ∧ set_var x y (z with mdomain := md) = set_var x y z with mdomain := md ∧ set_var x y (z with sh_mdomain := smd) = set_var x y z with sh_mdomain := smd ∧ set_var x y (z with permute := p) = set_var x y z with permute := p ∧ set_var x y (z with ptr_eq_oracle := po) = set_var x y z with ptr_eq_oracle := po ∧ set_var x y (z with ptr_eq_rel := prel) = set_var x y z with ptr_eq_rel := prel ∧ set_var x y (z with compile := c) = set_var x y z with compile := c ∧ set_var x y (z with compile_oracle := co) = set_var x y z with compile_oracle := co ∧ set_var x y (z with code_buffer := cb) = set_var x y z with code_buffer := cb ∧ set_var x y (z with data_buffer := db) = set_var x y z with data_buffer := db ∧ set_var x y (z with gc_fun := g) = set_var x y z with gc_fun := g ∧ set_var x y (z with handler := hd) = set_var x y z with handler := hd ∧ set_var x y (z with clock := clk) = set_var x y z with clock := clk ∧ set_var x y (z with termdep := tdep) = set_var x y z with termdep := tdep ∧ set_var x y (z with code := cd) = set_var x y z with code := cd ∧ set_var x y (z with be := b) = set_var x y z with be := b ∧ set_var x y (z with ffi := ffi) = set_var x y z with ffi := ffi -/
theorem set_var_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : Nat) (y : word_loc α) (z : state α C F) : ∀ ls fp store xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  set_var x y ({z with locals_size := ls}) = {set_var x y z with locals_size := ls} ∧
  set_var x y ({z with fp_regs := fp}) = {set_var x y z with fp_regs := fp} ∧
  set_var x y ({z with store := store}) = {set_var x y z with store := store} ∧
  set_var x y ({z with stack := xs}) = {set_var x y z with stack := xs} ∧
  set_var x y ({z with stack_limit := sl}) = {set_var x y z with stack_limit := sl} ∧
  set_var x y ({z with stack_max := sm}) = {set_var x y z with stack_max := sm} ∧
  set_var x y ({z with stack_size := ssize}) = {set_var x y z with stack_size := ssize} ∧
  set_var x y ({z with memory := m}) = {set_var x y z with memory := m} ∧
  set_var x y ({z with mdomain := md}) = {set_var x y z with mdomain := md} ∧
  set_var x y ({z with sh_mdomain := smd}) = {set_var x y z with sh_mdomain := smd} ∧
  set_var x y ({z with permute := p}) = {set_var x y z with permute := p} ∧
  set_var x y ({z with ptr_eq_oracle := po}) = {set_var x y z with ptr_eq_oracle := po} ∧
  set_var x y ({z with ptr_eq_rel := prel}) = {set_var x y z with ptr_eq_rel := prel} ∧
  set_var x y ({z with compile := c}) = {set_var x y z with compile := c} ∧
  set_var x y ({z with compile_oracle := co}) = {set_var x y z with compile_oracle := co} ∧
  set_var x y ({z with code_buffer := cb}) = {set_var x y z with code_buffer := cb} ∧
  set_var x y ({z with data_buffer := db}) = {set_var x y z with data_buffer := db} ∧
  set_var x y ({z with gc_fun := g}) = {set_var x y z with gc_fun := g} ∧
  set_var x y ({z with handler := hd}) = {set_var x y z with handler := hd} ∧
  set_var x y ({z with clock := clk}) = {set_var x y z with clock := clk} ∧
  set_var x y ({z with termdep := tdep}) = {set_var x y z with termdep := tdep} ∧
  set_var x y ({z with code := cd}) = {set_var x y z with code := cd} ∧
  set_var x y ({z with be := b}) = {set_var x y z with be := b} ∧
  set_var x y ({z with ffi := ffi} : state α C G) = ({set_var x y z with ffi := ffi} : state α C G) := by
  intros; and_intros <;> rfl
/- HOL4: (unset_var x z).locals_size = z.locals_size ∧ (unset_var x z).ptr_eq_oracle = z.ptr_eq_oracle ∧ (unset_var x z).ptr_eq_rel = z.ptr_eq_rel ∧ (unset_var x z).fp_regs = z.fp_regs ∧ (unset_var x z).store = z.store ∧ (unset_var x z).stack = z.stack ∧ (unset_var x z).stack_limit = z.stack_limit ∧ (unset_var x z).stack_max = z.stack_max ∧ (unset_var x z).stack_size = z.stack_size ∧ (unset_var x z).memory = z.memory ∧ (unset_var x z).mdomain = z.mdomain ∧ (unset_var x z).sh_mdomain = z.sh_mdomain ∧ (unset_var x z).permute = z.permute ∧ (unset_var x z).compile = z.compile ∧ (unset_var x z).compile_oracle = z.compile_oracle ∧ (unset_var x z).code_buffer = z.code_buffer ∧ (unset_var x z).data_buffer = z.data_buffer ∧ (unset_var x z).gc_fun = z.gc_fun ∧ (unset_var x z).handler = z.handler ∧ (unset_var x z).clock = z.clock ∧ (unset_var x z).termdep = z.termdep ∧ (unset_var x z).code = z.code ∧ ((unset_var x z).be ⇔ z.be) ∧ (unset_var x z).ffi = z.ffi -/
theorem unset_var_const {α C F : Type} [Nonempty C] [Nonempty F] (x : Nat) (z : state α C F) :
  (unset_var x z).locals_size = z.locals_size ∧ (unset_var x z).ptr_eq_oracle = z.ptr_eq_oracle ∧
  (unset_var x z).ptr_eq_rel = z.ptr_eq_rel ∧ (unset_var x z).fp_regs = z.fp_regs ∧ (unset_var x z).store = z.store ∧
  (unset_var x z).stack = z.stack ∧ (unset_var x z).stack_limit = z.stack_limit ∧ (unset_var x z).stack_max = z.stack_max ∧
  (unset_var x z).stack_size = z.stack_size ∧ (unset_var x z).memory = z.memory ∧ (unset_var x z).mdomain = z.mdomain ∧
  (unset_var x z).sh_mdomain = z.sh_mdomain ∧ (unset_var x z).permute = z.permute ∧ (unset_var x z).compile = z.compile ∧
  (unset_var x z).compile_oracle = z.compile_oracle ∧ (unset_var x z).code_buffer = z.code_buffer ∧
  (unset_var x z).data_buffer = z.data_buffer ∧ (unset_var x z).gc_fun = z.gc_fun ∧ (unset_var x z).handler = z.handler ∧
  (unset_var x z).clock = z.clock ∧ (unset_var x z).termdep = z.termdep ∧ (unset_var x z).code = z.code ∧
  ((unset_var x z).be ↔ z.be) ∧ (unset_var x z).ffi = z.ffi := by
  simp only [unset_var, and_self, iff_self]
/- HOL4: unset_var x (z with locals_size := ls) = unset_var x z with locals_size := ls ∧ unset_var x (z with fp_regs := fp) = unset_var x z with fp_regs := fp ∧ unset_var x (z with store := store) = unset_var x z with store := store ∧ unset_var x (z with stack := xs) = unset_var x z with stack := xs ∧ unset_var x (z with stack_limit := sl) = unset_var x z with stack_limit := sl ∧ unset_var x (z with stack_max := sm) = unset_var x z with stack_max := sm ∧ unset_var x (z with stack_size := ssize) = unset_var x z with stack_size := ssize ∧ unset_var x (z with memory := m) = unset_var x z with memory := m ∧ unset_var x (z with mdomain := md) = unset_var x z with mdomain := md ∧ unset_var x (z with sh_mdomain := smd) = unset_var x z with sh_mdomain := smd ∧ unset_var x (z with permute := p) = unset_var x z with permute := p ∧ unset_var x (z with ptr_eq_oracle := po) = unset_var x z with ptr_eq_oracle := po ∧ unset_var x (z with ptr_eq_rel := prel) = unset_var x z with ptr_eq_rel := prel ∧ unset_var x (z with compile := c) = unset_var x z with compile := c ∧ unset_var x (z with compile_oracle := co) = unset_var x z with compile_oracle := co ∧ unset_var x (z with code_buffer := cb) = unset_var x z with code_buffer := cb ∧ unset_var x (z with data_buffer := db) = unset_var x z with data_buffer := db ∧ unset_var x (z with gc_fun := g) = unset_var x z with gc_fun := g ∧ unset_var x (z with handler := hd) = unset_var x z with handler := hd ∧ unset_var x (z with clock := clk) = unset_var x z with clock := clk ∧ unset_var x (z with termdep := tdep) = unset_var x z with termdep := tdep ∧ unset_var x (z with code := cd) = unset_var x z with code := cd ∧ unset_var x (z with be := b) = unset_var x z with be := b ∧ unset_var x (z with ffi := ffi) = unset_var x z with ffi := ffi -/
theorem unset_var_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : Nat) (z : state α C F) : ∀ ls fp store xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  unset_var x ({z with locals_size := ls}) = {unset_var x z with locals_size := ls} ∧
  unset_var x ({z with fp_regs := fp}) = {unset_var x z with fp_regs := fp} ∧
  unset_var x ({z with store := store}) = {unset_var x z with store := store} ∧
  unset_var x ({z with stack := xs}) = {unset_var x z with stack := xs} ∧
  unset_var x ({z with stack_limit := sl}) = {unset_var x z with stack_limit := sl} ∧
  unset_var x ({z with stack_max := sm}) = {unset_var x z with stack_max := sm} ∧
  unset_var x ({z with stack_size := ssize}) = {unset_var x z with stack_size := ssize} ∧
  unset_var x ({z with memory := m}) = {unset_var x z with memory := m} ∧
  unset_var x ({z with mdomain := md}) = {unset_var x z with mdomain := md} ∧
  unset_var x ({z with sh_mdomain := smd}) = {unset_var x z with sh_mdomain := smd} ∧
  unset_var x ({z with permute := p}) = {unset_var x z with permute := p} ∧
  unset_var x ({z with ptr_eq_oracle := po}) = {unset_var x z with ptr_eq_oracle := po} ∧
  unset_var x ({z with ptr_eq_rel := prel}) = {unset_var x z with ptr_eq_rel := prel} ∧
  unset_var x ({z with compile := c}) = {unset_var x z with compile := c} ∧
  unset_var x ({z with compile_oracle := co}) = {unset_var x z with compile_oracle := co} ∧
  unset_var x ({z with code_buffer := cb}) = {unset_var x z with code_buffer := cb} ∧
  unset_var x ({z with data_buffer := db}) = {unset_var x z with data_buffer := db} ∧
  unset_var x ({z with gc_fun := g}) = {unset_var x z with gc_fun := g} ∧
  unset_var x ({z with handler := hd}) = {unset_var x z with handler := hd} ∧
  unset_var x ({z with clock := clk}) = {unset_var x z with clock := clk} ∧
  unset_var x ({z with termdep := tdep}) = {unset_var x z with termdep := tdep} ∧
  unset_var x ({z with code := cd}) = {unset_var x z with code := cd} ∧
  unset_var x ({z with be := b}) = {unset_var x z with be := b} ∧
  unset_var x ({z with ffi := ffi} : state α C G) = ({unset_var x z with ffi := ffi} : state α C G) := by
  intros; and_intros <;> rfl
/- HOL4: (set_vars x y z).locals_size = z.locals_size /\ (set_vars x y z).ptr_eq_oracle = z.ptr_eq_oracle /\ (set_vars x y z).ptr_eq_rel = z.ptr_eq_rel /\ (set_vars x y z).fp_regs = z.fp_regs /\ (set_vars x y z).store = z.store /\ (set_vars x y z).stack = z.stack /\ (set_vars x y z).stack_limit = z.stack_limit /\ (set_vars x y z).stack_max = z.stack_max /\ (set_vars x y z).stack_size = z.stack_size /\ (set_vars x y z).memory = z.memory /\ (set_vars x y z).mdomain = z.mdomain /\ (set_vars x y z).sh_mdomain = z.sh_mdomain /\ (set_vars x y z).permute = z.permute /\ (set_vars x y z).compile = z.compile /\ (set_vars x y z).compile_oracle = z.compile_oracle /\ (set_vars x y z).code_buffer = z.code_buffer /\ (set_vars x y z).data_buffer = z.data_buffer /\ (set_vars x y z).gc_fun = z.gc_fun /\ (set_vars x y z).handler = z.handler /\ (set_vars x y z).clock = z.clock /\ (set_vars x y z).termdep = z.termdep /\ (set_vars x y z).code = z.code /\ (set_vars x y z).be = z.be /\ (set_vars x y z).ffi = z.ffi -/
theorem set_vars_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : List Nat) (y : List (word_loc α)) (z : state α C F) :
  (set_vars x y z).locals_size = z.locals_size ∧ (set_vars x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧
  (set_vars x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (set_vars x y z).fp_regs = z.fp_regs ∧
  (set_vars x y z).store = z.store ∧ (set_vars x y z).stack = z.stack ∧
  (set_vars x y z).stack_limit = z.stack_limit ∧ (set_vars x y z).stack_max = z.stack_max ∧
  (set_vars x y z).stack_size = z.stack_size ∧ (set_vars x y z).memory = z.memory ∧
  (set_vars x y z).mdomain = z.mdomain ∧ (set_vars x y z).sh_mdomain = z.sh_mdomain ∧
  (set_vars x y z).permute = z.permute ∧ (set_vars x y z).compile = z.compile ∧
  (set_vars x y z).compile_oracle = z.compile_oracle ∧ (set_vars x y z).code_buffer = z.code_buffer ∧
  (set_vars x y z).data_buffer = z.data_buffer ∧ (set_vars x y z).gc_fun = z.gc_fun ∧
  (set_vars x y z).handler = z.handler ∧ (set_vars x y z).clock = z.clock ∧
  (set_vars x y z).termdep = z.termdep ∧ (set_vars x y z).code = z.code ∧
  ((set_vars x y z).be ↔ z.be) ∧ (set_vars x y z).ffi = z.ffi := by
  simp only [set_vars, and_self, iff_self]
/- HOL4: set_vars x y (z with locals_size := ls) = set_vars x y z with locals_size := ls /\ set_vars x y (z with fp_regs := fp) = set_vars x y z with fp_regs := fp /\ set_vars x y (z with store := store) = set_vars x y z with store := store /\ set_vars x y (z with stack := xs) = set_vars x y z with stack := xs /\ set_vars x y (z with stack_limit := sl) = set_vars x y z with stack_limit := sl /\ set_vars x y (z with stack_max := sm) = set_vars x y z with stack_max := sm /\ set_vars x y (z with stack_size := ssize) = set_vars x y z with stack_size := ssize /\ set_vars x y (z with memory := m) = set_vars x y z with memory := m /\ set_vars x y (z with mdomain := md) = set_vars x y z with mdomain := md /\ set_vars x y (z with sh_mdomain := smd) = set_vars x y z with sh_mdomain := smd /\ set_vars x y (z with permute := p) = set_vars x y z with permute := p /\ set_vars x y (z with ptr_eq_oracle := po) = set_vars x y z with ptr_eq_oracle := po /\ set_vars x y (z with ptr_eq_rel := prel) = set_vars x y z with ptr_eq_rel := prel /\ set_vars x y (z with compile := c) = set_vars x y z with compile := c /\ set_vars x y (z with compile_oracle := co) = set_vars x y z with compile_oracle := co /\ set_vars x y (z with code_buffer := cb) = set_vars x y z with code_buffer := cb /\ set_vars x y (z with data_buffer := db) = set_vars x y z with data_buffer := db /\ set_vars x y (z with gc_fun := g) = set_vars x y z with gc_fun := g /\ set_vars x y (z with handler := hd) = set_vars x y z with handler := hd /\ set_vars x y (z with clock := clk) = set_vars x y z with clock := clk /\ set_vars x y (z with termdep := tdep) = set_vars x y z with termdep := tdep /\ set_vars x y (z with code := cd) = set_vars x y z with code := cd /\ set_vars x y (z with be := b) = set_vars x y z with be := b /\ set_vars x y (z with ffi := ffi) = set_vars x y z with ffi := ffi -/
theorem set_vars_with_const {α C F G : Type} [Nonempty C] [Nonempty F]
    (x : List Nat) (y : List (word_loc α)) (z : state α C F) : ∀
  (l : HOL.num_map (word_loc α)) ls fp store (xs : List (stack_frame α)) sl sm ssize m md smd p po prel c
  (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  set_vars x y ({z with locals_size := ls}) = {set_vars x y z with locals_size := ls} ∧
  set_vars x y ({z with fp_regs := fp}) = {set_vars x y z with fp_regs := fp} ∧
  set_vars x y ({z with store := store}) = {set_vars x y z with store := store} ∧
  set_vars x y ({z with stack := xs}) = {set_vars x y z with stack := xs} ∧
  set_vars x y ({z with stack_limit := sl}) = {set_vars x y z with stack_limit := sl} ∧
  set_vars x y ({z with stack_max := sm}) = {set_vars x y z with stack_max := sm} ∧
  set_vars x y ({z with stack_size := ssize}) = {set_vars x y z with stack_size := ssize} ∧
  set_vars x y ({z with memory := m}) = {set_vars x y z with memory := m} ∧
  set_vars x y ({z with mdomain := md}) = {set_vars x y z with mdomain := md} ∧
  set_vars x y ({z with sh_mdomain := smd}) = {set_vars x y z with sh_mdomain := smd} ∧
  set_vars x y ({z with permute := p}) = {set_vars x y z with permute := p} ∧
  set_vars x y ({z with ptr_eq_oracle := po}) = {set_vars x y z with ptr_eq_oracle := po} ∧
  set_vars x y ({z with ptr_eq_rel := prel}) = {set_vars x y z with ptr_eq_rel := prel} ∧
  set_vars x y ({z with compile := c}) = {set_vars x y z with compile := c} ∧
  set_vars x y ({z with compile_oracle := co}) = {set_vars x y z with compile_oracle := co} ∧
  set_vars x y ({z with code_buffer := cb}) = {set_vars x y z with code_buffer := cb} ∧
  set_vars x y ({z with data_buffer := db}) = {set_vars x y z with data_buffer := db} ∧
  set_vars x y ({z with gc_fun := g}) = {set_vars x y z with gc_fun := g} ∧
  set_vars x y ({z with handler := hd}) = {set_vars x y z with handler := hd} ∧
  set_vars x y ({z with clock := clk}) = {set_vars x y z with clock := clk} ∧
  set_vars x y ({z with termdep := tdep}) = {set_vars x y z with termdep := tdep} ∧
  set_vars x y ({z with code := cd}) = {set_vars x y z with code := cd} ∧
  set_vars x y ({z with be := b}) = {set_vars x y z with be := b} ∧
  set_vars x y ({z with ffi := ffi} : state α C G) = ({set_vars x y z with ffi := ffi} : state α C G) := by
  intros; and_intros <;> rfl
/- HOL4: get_store x (y with locals := l) = get_store x y /\ get_store x (y with locals_size := ls) = get_store x y /\ get_store x (y with fp_regs := fp) = get_store x y /\ get_store x (y with stack := xs) = get_store x y /\ get_store x (y with stack_limit := sl) = get_store x y /\ get_store x (y with stack_max := sm) = get_store x y /\ get_store x (y with stack_size := ssize) = get_store x y /\ get_store x (y with memory := m) = get_store x y /\ get_store x (y with mdomain := md) = get_store x y /\ get_store x (y with sh_mdomain := smd) = get_store x y /\ get_store x (y with permute := p) = get_store x y /\ get_store x (y with ptr_eq_oracle := po) = get_store x y /\ get_store x (y with ptr_eq_rel := prel) = get_store x y /\ get_store x (y with compile := c) = get_store x y /\ get_store x (y with compile_oracle := co) = get_store x y /\ get_store x (y with code_buffer := cb) = get_store x y /\ get_store x (y with data_buffer := db) = get_store x y /\ get_store x (y with gc_fun := g) = get_store x y /\ get_store x (y with handler := hd) = get_store x y /\ get_store x (y with clock := clk) = get_store x y /\ get_store x (y with termdep := tdep) = get_store x y /\ get_store x (y with code := cd) = get_store x y /\ get_store x (y with be := b) = get_store x y /\ get_store x (y with ffi := ffi) = get_store x y -/
theorem get_store_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : store_name) (y : state α C F) :
    ∀ l ls fp xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
    get_store x ({y with locals := l}) = get_store x y ∧
    get_store x ({y with locals_size := ls}) = get_store x y ∧
    get_store x ({y with fp_regs := fp}) = get_store x y ∧
    get_store x ({y with stack := xs}) = get_store x y ∧
    get_store x ({y with stack_limit := sl}) = get_store x y ∧
    get_store x ({y with stack_max := sm}) = get_store x y ∧
    get_store x ({y with stack_size := ssize}) = get_store x y ∧
    get_store x ({y with memory := m}) = get_store x y ∧
    get_store x ({y with mdomain := md}) = get_store x y ∧
    get_store x ({y with sh_mdomain := smd}) = get_store x y ∧
    get_store x ({y with permute := p}) = get_store x y ∧
    get_store x ({y with ptr_eq_oracle := po}) = get_store x y ∧
    get_store x ({y with ptr_eq_rel := prel}) = get_store x y ∧
    get_store x ({y with compile := c}) = get_store x y ∧
    get_store x ({y with compile_oracle := co}) = get_store x y ∧
    get_store x ({y with code_buffer := cb}) = get_store x y ∧
    get_store x ({y with data_buffer := db}) = get_store x y ∧
    get_store x ({y with gc_fun := g}) = get_store x y ∧
    get_store x ({y with handler := hd}) = get_store x y ∧
    get_store x ({y with clock := clk}) = get_store x y ∧
    get_store x ({y with termdep := tdep}) = get_store x y ∧
    get_store x ({y with code := cd}) = get_store x y ∧
    get_store x ({y with be := b}) = get_store x y ∧
    get_store x ({y with ffi := ffi} : state α C G) = get_store x y := by
  intros; and_intros <;> rfl
/- HOL4: (set_store x y z).locals = z.locals ∧ (set_store x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧ (set_store x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (set_store x y z).locals_size = z.locals_size ∧ (set_store x y z).fp_regs = z.fp_regs ∧ (set_store x y z).stack = z.stack ∧ (set_store x y z).stack_limit = z.stack_limit ∧ (set_store x y z).stack_max = z.stack_max ∧ (set_store x y z).stack_size = z.stack_size ∧ (set_store x y z).memory = z.memory ∧ (set_store x y z).mdomain = z.mdomain ∧ (set_store x y z).sh_mdomain = z.sh_mdomain ∧ (set_store x y z).permute = z.permute ∧ (set_store x y z).compile = z.compile ∧ (set_store x y z).compile_oracle = z.compile_oracle ∧ (set_store x y z).code_buffer = z.code_buffer ∧ (set_store x y z).data_buffer = z.data_buffer ∧ (set_store x y z).gc_fun = z.gc_fun ∧ (set_store x y z).handler = z.handler ∧ (set_store x y z).clock = z.clock ∧ (set_store x y z).termdep = z.termdep ∧ (set_store x y z).code = z.code ∧ ((set_store x y z).be ⇔ z.be) ∧ (set_store x y z).ffi = z.ffi -/
theorem set_store_const {α C F : Type} [Nonempty C] [Nonempty F] (x : store_name) (y : word_loc α) (z : state α C F) :
  (set_store x y z).locals = z.locals ∧ (set_store x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧
  (set_store x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (set_store x y z).locals_size = z.locals_size ∧
  (set_store x y z).fp_regs = z.fp_regs ∧ (set_store x y z).stack = z.stack ∧ (set_store x y z).stack_limit = z.stack_limit ∧
  (set_store x y z).stack_max = z.stack_max ∧ (set_store x y z).stack_size = z.stack_size ∧
  (set_store x y z).memory = z.memory ∧ (set_store x y z).mdomain = z.mdomain ∧ (set_store x y z).sh_mdomain = z.sh_mdomain ∧
  (set_store x y z).permute = z.permute ∧ (set_store x y z).compile = z.compile ∧
  (set_store x y z).compile_oracle = z.compile_oracle ∧ (set_store x y z).code_buffer = z.code_buffer ∧
  (set_store x y z).data_buffer = z.data_buffer ∧ (set_store x y z).gc_fun = z.gc_fun ∧ (set_store x y z).handler = z.handler ∧
  (set_store x y z).clock = z.clock ∧ (set_store x y z).termdep = z.termdep ∧ (set_store x y z).code = z.code ∧
  ((set_store x y z).be ↔ z.be) ∧ (set_store x y z).ffi = z.ffi := by
  simp only [set_store, and_self, iff_self]
/- HOL4: set_store x y (z with locals := l) = set_store x y z with locals := l ∧ set_store x y (z with locals_size := ls) = set_store x y z with locals_size := ls ∧ set_store x y (z with fp_regs := fp) = set_store x y z with fp_regs := fp ∧ set_store x y (z with stack := xs) = set_store x y z with stack := xs ∧ set_store x y (z with stack_limit := sl) = set_store x y z with stack_limit := sl ∧ set_store x y (z with stack_max := sm) = set_store x y z with stack_max := sm ∧ set_store x y (z with stack_size := ssize) = set_store x y z with stack_size := ssize ∧ set_store x y (z with memory := m) = set_store x y z with memory := m ∧ set_store x y (z with mdomain := md) = set_store x y z with mdomain := md ∧ set_store x y (z with sh_mdomain := smd) = set_store x y z with sh_mdomain := smd ∧ set_store x y (z with permute := p) = set_store x y z with permute := p ∧ set_store x y (z with ptr_eq_oracle := po) = set_store x y z with ptr_eq_oracle := po ∧ set_store x y (z with ptr_eq_rel := prel) = set_store x y z with ptr_eq_rel := prel ∧ set_store x y (z with compile := c) = set_store x y z with compile := c ∧ set_store x y (z with compile_oracle := co) = set_store x y z with compile_oracle := co ∧ set_store x y (z with code_buffer := cb) = set_store x y z with code_buffer := cb ∧ set_store x y (z with data_buffer := db) = set_store x y z with data_buffer := db ∧ set_store x y (z with gc_fun := g) = set_store x y z with gc_fun := g ∧ set_store x y (z with handler := hd) = set_store x y z with handler := hd ∧ set_store x y (z with clock := clk) = set_store x y z with clock := clk ∧ set_store x y (z with termdep := tdep) = set_store x y z with termdep := tdep ∧ set_store x y (z with code := cd) = set_store x y z with code := cd ∧ set_store x y (z with be := b) = set_store x y z with be := b ∧ set_store x y (z with ffi := ffi) = set_store x y z with ffi := ffi -/
theorem set_store_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : store_name) (y : word_loc α) (z : state α C F) : ∀ l ls fp xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  set_store x y ({z with locals := l}) = {set_store x y z with locals := l} ∧ set_store x y ({z with locals_size := ls}) = {set_store x y z with locals_size := ls} ∧
  set_store x y ({z with fp_regs := fp}) = {set_store x y z with fp_regs := fp} ∧ set_store x y ({z with stack := xs}) = {set_store x y z with stack := xs} ∧
  set_store x y ({z with stack_limit := sl}) = {set_store x y z with stack_limit := sl} ∧ set_store x y ({z with stack_max := sm}) = {set_store x y z with stack_max := sm} ∧
  set_store x y ({z with stack_size := ssize}) = {set_store x y z with stack_size := ssize} ∧ set_store x y ({z with memory := m}) = {set_store x y z with memory := m} ∧
  set_store x y ({z with mdomain := md}) = {set_store x y z with mdomain := md} ∧ set_store x y ({z with sh_mdomain := smd}) = {set_store x y z with sh_mdomain := smd} ∧
  set_store x y ({z with permute := p}) = {set_store x y z with permute := p} ∧ set_store x y ({z with ptr_eq_oracle := po}) = {set_store x y z with ptr_eq_oracle := po} ∧
  set_store x y ({z with ptr_eq_rel := prel}) = {set_store x y z with ptr_eq_rel := prel} ∧ set_store x y ({z with compile := c}) = {set_store x y z with compile := c} ∧
  set_store x y ({z with compile_oracle := co}) = {set_store x y z with compile_oracle := co} ∧ set_store x y ({z with code_buffer := cb}) = {set_store x y z with code_buffer := cb} ∧
  set_store x y ({z with data_buffer := db}) = {set_store x y z with data_buffer := db} ∧ set_store x y ({z with gc_fun := g}) = {set_store x y z with gc_fun := g} ∧
  set_store x y ({z with handler := hd}) = {set_store x y z with handler := hd} ∧ set_store x y ({z with clock := clk}) = {set_store x y z with clock := clk} ∧
  set_store x y ({z with termdep := tdep}) = {set_store x y z with termdep := tdep} ∧ set_store x y ({z with code := cd}) = {set_store x y z with code := cd} ∧
  set_store x y ({z with be := b}) = {set_store x y z with be := b} ∧
  set_store x y ({z with ffi := ffi} : state α C G) = ({set_store x y z with ffi := ffi} : state α C G) := by
  intros; and_intros <;> rfl
/- HOL4: (push_env x y z).clock = z.clock /\ (push_env x y z).ptr_eq_oracle = z.ptr_eq_oracle /\ (push_env x y z).ptr_eq_rel = z.ptr_eq_rel /\ (push_env x y z).memory = z.memory /\ (push_env x y z).store = z.store /\ (push_env x NONE z).handler = z.handler /\ (push_env x y z).ffi = z.ffi /\ (push_env x y z).termdep = z.termdep /\ (push_env x y z).data_buffer = z.data_buffer /\ (push_env x y z).code_buffer = z.code_buffer /\ (push_env x y z).compile = z.compile /\ (push_env x y z).compile_oracle = z.compile_oracle /\ (push_env x y z).mdomain = z.mdomain /\ (push_env x y z).sh_mdomain = z.sh_mdomain /\ (push_env x y z).gc_fun = z.gc_fun /\ (push_env x y z).be = z.be /\ (push_env x y z).fp_regs = z.fp_regs /\ (push_env x y z).code = z.code /\ (push_env x y z).stack_limit = z.stack_limit /\ (push_env x y z).stack_size = z.stack_size -/
theorem push_env_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (y : Option (Nat × wordLang.prog × Nat × Nat)) (z : state α C F) :
  (push_env x y z).clock = z.clock ∧ (push_env x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧
  (push_env x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (push_env x y z).memory = z.memory ∧
  (push_env x y z).store = z.store ∧ (push_env x none z).handler = z.handler ∧
  (push_env x y z).ffi = z.ffi ∧ (push_env x y z).termdep = z.termdep ∧
  (push_env x y z).data_buffer = z.data_buffer ∧ (push_env x y z).code_buffer = z.code_buffer ∧
  (push_env x y z).compile = z.compile ∧ (push_env x y z).compile_oracle = z.compile_oracle ∧
  (push_env x y z).mdomain = z.mdomain ∧ (push_env x y z).sh_mdomain = z.sh_mdomain ∧
  (push_env x y z).gc_fun = z.gc_fun ∧ ((push_env x y z).be ↔ z.be) ∧
  (push_env x y z).fp_regs = z.fp_regs ∧ (push_env x y z).code = z.code ∧
  (push_env x y z).stack_limit = z.stack_limit ∧ (push_env x y z).stack_size = z.stack_size := by
  simp [push_env]
/- HOL4: push_env x y (z with clock := k) = push_env x y z with clock := k /\ push_env x y (z with compile := c) = push_env x y z with compile := c /\ push_env x y (z with compile_oracle := co) = push_env x y z with compile_oracle := co /\ push_env x y (z with code := code) = push_env x y z with code := code /\ push_env x y (z with termdep := termdep) = push_env x y z with termdep := termdep /\ push_env x y (z with locals := l) = push_env x y z with locals := l /\ push_env x y (z with ptr_eq_oracle := po) = push_env x y z with ptr_eq_oracle := po /\ push_env x y (z with ptr_eq_rel := prel) = push_env x y z with ptr_eq_rel := prel -/
theorem push_env_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (y : Option (Nat × wordLang.prog × Nat × Nat)) (z : state α C F)
    (k termdep : Nat)
    (l : HOL.num_map (word_loc α))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  push_env x y ({z with clock := k}) = {push_env x y z with clock := k} ∧
  push_env x y ({z with compile := c}) = {push_env x y z with compile := c} ∧
  push_env x y ({z with compile_oracle := co}) = {push_env x y z with compile_oracle := co} ∧
  push_env x y ({z with code := code}) = {push_env x y z with code := code} ∧
  push_env x y ({z with termdep := termdep}) = {push_env x y z with termdep := termdep} ∧
  push_env x y ({z with locals := l}) = {push_env x y z with locals := l} ∧
  push_env x y ({z with ptr_eq_oracle := po}) = {push_env x y z with ptr_eq_oracle := po} ∧
  push_env x y ({z with ptr_eq_rel := prel}) = {push_env x y z with ptr_eq_rel := prel} := by
  simp [push_env]
/- HOL4: pop_env x = SOME y ⇒ pop_env x = SOME y ⇒ y.clock = x.clock /\ y.ptr_eq_oracle = x.ptr_eq_oracle /\ y.ptr_eq_rel = x.ptr_eq_rel /\ y.ffi = x.ffi /\ y.be = x.be /\ y.compile = x.compile /\ y.compile_oracle = x.compile_oracle /\ y.memory = x.memory /\ y.mdomain = x.mdomain /\ y.sh_mdomain = x.sh_mdomain /\ y.store = x.store /\ y.fp_regs = x.fp_regs /\ y.gc_fun = x.gc_fun /\ y.termdep = x.termdep /\ y.permute = x.permute /\ y.data_buffer = x.data_buffer /\ y.code_buffer = x.code_buffer /\ y.code = x.code /\ y.stack_limit = x.stack_limit /\ y.stack_max = x.stack_max /\ y.stack_size = x.stack_size -/
theorem pop_env_const {α C F : Type} [Nonempty C] [Nonempty F] (x : state α C F) (y : state α C F) :
  pop_env x = some y → pop_env x = some y →
  y.clock = x.clock ∧ y.ptr_eq_oracle = x.ptr_eq_oracle ∧ y.ptr_eq_rel = x.ptr_eq_rel ∧
  y.ffi = x.ffi ∧ (y.be ↔ x.be) ∧ y.compile = x.compile ∧ y.compile_oracle = x.compile_oracle ∧
  y.memory = x.memory ∧ y.mdomain = x.mdomain ∧ y.sh_mdomain = x.sh_mdomain ∧ y.store = x.store ∧
  y.fp_regs = x.fp_regs ∧ y.gc_fun = x.gc_fun ∧ y.termdep = x.termdep ∧ y.permute = x.permute ∧
  y.data_buffer = x.data_buffer ∧ y.code_buffer = x.code_buffer ∧ y.code = x.code ∧
  y.stack_limit = x.stack_limit ∧ y.stack_max = x.stack_max ∧ y.stack_size = x.stack_size := by
  intro h1 h2
  unfold pop_env at h1
  cases hs : x.stack with
  | nil => simp [hs] at h1
  | cons f fs =>
      cases f with
      | StackFrame m e0 e h =>
          cases h <;> simp [hs] at h1 <;> cases h1 <;> simp
/- HOL4: pop_env (z with clock := k) = OPTION_MAP (λs. s with clock := k) (pop_env z) /\ pop_env (z with compile := c) = OPTION_MAP (λs. s with compile := c) (pop_env z) /\ pop_env (z with compile_oracle := co) = OPTION_MAP (λs. s with compile_oracle := co) (pop_env z) /\ pop_env (z with code := code) = OPTION_MAP (λs. s with code := code) (pop_env z) /\ pop_env (z with termdep := termdep) = OPTION_MAP (λs. s with termdep := termdep) (pop_env z) /\ pop_env (z with permute := perm) = OPTION_MAP (λs. s with permute := perm) (pop_env z) /\ pop_env (z with ptr_eq_oracle := po) = OPTION_MAP (λs. s with ptr_eq_oracle := po) (pop_env z) /\ pop_env (z with ptr_eq_rel := prel) = OPTION_MAP (λs. s with ptr_eq_rel := prel) (pop_env z) /\ pop_env (z with locals := l) = pop_env z /\ pop_env (z with locals_size := ls) = pop_env z -/
theorem pop_env_with_const {α C F : Type} [Nonempty C] [Nonempty F] (z : state α C F)
    (k termdep : Nat)
    (l : HOL.num_map (word_loc α))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  pop_env ({z with clock := k}) = HOL.OPTION_MAP (fun s : state α C F => {s with clock := k}) (pop_env z) ∧
  pop_env ({z with compile := c}) = HOL.OPTION_MAP (fun s : state α C F => {s with compile := c}) (pop_env z) ∧
  pop_env ({z with compile_oracle := co}) = HOL.OPTION_MAP (fun s : state α C F => {s with compile_oracle := co}) (pop_env z) ∧
  pop_env ({z with code := code}) = HOL.OPTION_MAP (fun s : state α C F => {s with code := code}) (pop_env z) ∧
  pop_env ({z with termdep := termdep}) = HOL.OPTION_MAP (fun s : state α C F => {s with termdep := termdep}) (pop_env z) ∧
  pop_env ({z with permute := perm}) = HOL.OPTION_MAP (fun s : state α C F => {s with permute := perm}) (pop_env z) ∧
  pop_env ({z with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun s : state α C F => {s with ptr_eq_oracle := po}) (pop_env z) ∧
  pop_env ({z with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun s : state α C F => {s with ptr_eq_rel := prel}) (pop_env z) ∧
  pop_env ({z with locals := l}) = pop_env z ∧ pop_env ({z with locals_size := ls}) = pop_env z := by
  cases hs : z.stack with
  | nil => simp [pop_env, hs, HOL.OPTION_MAP]
  | cons f fs =>
      cases f with
      | StackFrame m e0 e h =>
          cases h <;> simp [pop_env, hs, HOL.OPTION_MAP]
/- HOL4: pop_env r = SOME x ⇒ r.ptr_eq_oracle = x.ptr_eq_oracle /\ r.ptr_eq_rel = x.ptr_eq_rel /\ r.code = x.code /\ r.code_buffer = x.code_buffer /\ r.data_buffer = x.data_buffer /\ r.gc_fun = x.gc_fun /\ r.clock = x.clock /\ r.be = x.be /\ r.mdomain = x.mdomain /\ r.sh_mdomain = x.sh_mdomain /\ r.compile = x.compile /\ r.compile_oracle = x.compile_oracle /\ r.stack_limit = x.stack_limit /\ r.stack_max = x.stack_max /\ r.stack_size = x.stack_size -/
theorem pop_env_code_gc_fun_clock {α C F : Type} [Nonempty C] [Nonempty F] (r x : state α C F) :
  pop_env r = some x → r.ptr_eq_oracle = x.ptr_eq_oracle ∧ r.ptr_eq_rel = x.ptr_eq_rel ∧
  r.code = x.code ∧ r.code_buffer = x.code_buffer ∧ r.data_buffer = x.data_buffer ∧ r.gc_fun = x.gc_fun ∧
  r.clock = x.clock ∧ (r.be ↔ x.be) ∧ r.mdomain = x.mdomain ∧ r.sh_mdomain = x.sh_mdomain ∧
  r.compile = x.compile ∧ r.compile_oracle = x.compile_oracle ∧ r.stack_limit = x.stack_limit ∧
  r.stack_max = x.stack_max ∧ r.stack_size = x.stack_size := by
  intro hx
  unfold pop_env at hx
  cases hs : r.stack with
  | nil => simp [hs] at hx
  | cons f fs =>
      cases f with
      | StackFrame m e0 e h =>
          cases h <;> simp [hs] at hx <;> cases hx <;> simp
/- HOL4: (call_env x ss y).store = y.store /\ (call_env x ss y).ptr_eq_oracle = y.ptr_eq_oracle /\ (call_env x ss y).ptr_eq_rel = y.ptr_eq_rel /\ (call_env x ss y).termdep = y.termdep /\ (call_env x ss y).clock = y.clock /\ (call_env x ss y).handler = y.handler /\ (call_env x ss y).stack = y.stack /\ (call_env x ss y).compile_oracle = y.compile_oracle /\ (call_env x ss y).compile = y.compile /\ (call_env x ss y).be = y.be /\ (call_env x ss y).memory = y.memory /\ (call_env x ss y).mdomain = y.mdomain /\ (call_env x ss y).sh_mdomain = y.sh_mdomain /\ (call_env x ss y).gc_fun = y.gc_fun /\ (call_env x ss y).ffi = y.ffi /\ (call_env x ss y).code = y.code /\ (call_env x ss y).code_buffer = y.code_buffer /\ (call_env x ss y).data_buffer = y.data_buffer /\ (call_env x ss y).stack_limit = y.stack_limit /\ (call_env x ss y).stack_size = y.stack_size -/
theorem call_env_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : List (word_loc α)) (ss : Option Nat) (y : state α C F) :
  (call_env x ss y).store = y.store ∧ (call_env x ss y).ptr_eq_oracle = y.ptr_eq_oracle ∧
  (call_env x ss y).ptr_eq_rel = y.ptr_eq_rel ∧ (call_env x ss y).termdep = y.termdep ∧
  (call_env x ss y).clock = y.clock ∧ (call_env x ss y).handler = y.handler ∧
  (call_env x ss y).stack = y.stack ∧ (call_env x ss y).compile_oracle = y.compile_oracle ∧
  (call_env x ss y).compile = y.compile ∧ ((call_env x ss y).be ↔ y.be) ∧
  (call_env x ss y).memory = y.memory ∧ (call_env x ss y).mdomain = y.mdomain ∧
  (call_env x ss y).sh_mdomain = y.sh_mdomain ∧ (call_env x ss y).gc_fun = y.gc_fun ∧
  (call_env x ss y).ffi = y.ffi ∧ (call_env x ss y).code = y.code ∧
  (call_env x ss y).code_buffer = y.code_buffer ∧ (call_env x ss y).data_buffer = y.data_buffer ∧
  (call_env x ss y).stack_limit = y.stack_limit ∧ (call_env x ss y).stack_size = y.stack_size := by
  simp [call_env]
/- HOL4: call_env x ss (y with locals := l) = call_env x ss y /\ call_env x ss (y with clock := k) = call_env x ss y with clock := k /\ call_env x ss (y with termdep := termdep) = call_env x ss y with termdep := termdep /\ call_env x ss (y with compile := c) = call_env x ss y with compile := c /\ call_env x ss (y with compile_oracle := co) = call_env x ss y with compile_oracle := co /\ call_env x ss (y with code := code) = call_env x ss y with code := code /\ call_env x ss (y with handler := k) = call_env x ss y with handler := k /\ call_env x ss (y with permute := perm) = call_env x ss y with permute := perm /\ call_env x ss (y with ptr_eq_oracle := po) = call_env x ss y with ptr_eq_oracle := po /\ call_env x ss (y with ptr_eq_rel := prel) = call_env x ss y with ptr_eq_rel := prel -/
theorem call_env_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : List (word_loc α)) (ss : Option Nat) (y : state α C F)
    (k termdep : Nat) (l : HOL.num_map (word_loc α))
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  call_env x ss ({y with locals := l}) = call_env x ss y ∧
  call_env x ss ({y with clock := k}) = {call_env x ss y with clock := k} ∧
  call_env x ss ({y with termdep := termdep}) = {call_env x ss y with termdep := termdep} ∧
  call_env x ss ({y with compile := c}) = {call_env x ss y with compile := c} ∧
  call_env x ss ({y with compile_oracle := co}) = {call_env x ss y with compile_oracle := co} ∧
  call_env x ss ({y with code := code}) = {call_env x ss y with code := code} ∧
  call_env x ss ({y with handler := k}) = {call_env x ss y with handler := k} ∧
  call_env x ss ({y with permute := perm}) = {call_env x ss y with permute := perm} ∧
  call_env x ss ({y with ptr_eq_oracle := po}) = {call_env x ss y with ptr_eq_oracle := po} ∧
  call_env x ss ({y with ptr_eq_rel := prel}) = {call_env x ss y with ptr_eq_rel := prel} := by
  simp [call_env]
/- HOL4: (flush_state b y).clock = y.clock /\ (flush_state b y).compile_oracle = y.compile_oracle /\ (flush_state b y).compile = y.compile /\ (flush_state b y).be = y.be /\ (flush_state b y).gc_fun = y.gc_fun /\ (flush_state b y).ffi = y.ffi /\ (flush_state b y).code = y.code /\ (flush_state b y).code_buffer = y.code_buffer /\ (flush_state b y).data_buffer = y.data_buffer /\ (flush_state b y).stack_limit = y.stack_limit /\ (flush_state b y).stack_size = y.stack_size /\ (flush_state b y).ptr_eq_oracle = y.ptr_eq_oracle /\ (flush_state b y).ptr_eq_rel = y.ptr_eq_rel /\ (flush_state F y).stack = y.stack -/
theorem flush_state_const {α C F : Type} [Nonempty C] [Nonempty F] (b : Prop) (y : state α C F) :
  (flush_state b y).clock = y.clock ∧ (flush_state b y).compile_oracle = y.compile_oracle ∧
  (flush_state b y).compile = y.compile ∧ ((flush_state b y).be ↔ y.be) ∧
  (flush_state b y).gc_fun = y.gc_fun ∧ (flush_state b y).ffi = y.ffi ∧
  (flush_state b y).code = y.code ∧ (flush_state b y).code_buffer = y.code_buffer ∧
  (flush_state b y).data_buffer = y.data_buffer ∧ (flush_state b y).stack_limit = y.stack_limit ∧
  (flush_state b y).stack_size = y.stack_size ∧ (flush_state b y).ptr_eq_oracle = y.ptr_eq_oracle ∧
  (flush_state b y).ptr_eq_rel = y.ptr_eq_rel ∧ (flush_state False y).stack = y.stack := by
  by_cases h : b <;> simp [flush_state, h]
/- HOL4: flush_state b (y with locals := l) = flush_state b y /\ flush_state b (y with locals_size := ls) = flush_state b y /\ flush_state T (y with stack := xs) = flush_state T y /\ flush_state b (y with permute := p) = flush_state b y with permute := p /\ flush_state b (y with ptr_eq_oracle := po) = flush_state b y with ptr_eq_oracle := po /\ flush_state b (y with ptr_eq_rel := prel) = flush_state b y with ptr_eq_rel := prel /\ flush_state b (y with stack_max := sm) = flush_state b y with stack_max := sm /\ flush_state b (y with clock := k) = flush_state b y with clock := k /\ flush_state b (y with compile_oracle := co) = flush_state b y with compile_oracle := co -/
theorem flush_state_with_const {α C F : Type} [Nonempty C] [Nonempty F] (b : Prop) (y : state α C F)
    (k : Nat) (l : HOL.num_map (word_loc α)) (ls : Option Nat)
    (xs : List (stack_frame α)) (perm : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
    
  flush_state b ({y with locals := l}) = flush_state b y ∧ flush_state b ({y with locals_size := ls}) = flush_state b y ∧
  flush_state True ({y with stack := xs}) = flush_state True y ∧
  flush_state b ({y with permute := p}) = {flush_state b y with permute := p} ∧
  flush_state b ({y with ptr_eq_oracle := po}) = {flush_state b y with ptr_eq_oracle := po} ∧
  flush_state b ({y with ptr_eq_rel := prel}) = {flush_state b y with ptr_eq_rel := prel} ∧
  flush_state b ({y with stack_max := sm}) = {flush_state b y with stack_max := sm} ∧
  flush_state b ({y with clock := k}) = {flush_state b y with clock := k} ∧
  flush_state b ({y with compile_oracle := (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))}) = {flush_state b y with compile_oracle := co} := by
  by_cases h : b <;> simp [flush_state, h]
/- HOL4: has_space x (y with clock := k) = has_space x y /\ has_space x (y with compile := c) = has_space x y /\ has_space x (y with compile_oracle := co) = has_space x y /\ has_space x (y with code := code) = has_space x y /\ has_space x (y with termdep := termdep) = has_space x y /\ has_space x (y with locals := l) = has_space x y /\ has_space x (y with locals_size := ls) = has_space x y /\ has_space x (y with stack := xs) = has_space x y /\ has_space x (y with ptr_eq_oracle := po) = has_space x y /\ has_space x (y with ptr_eq_rel := prel) = has_space x y -/
theorem has_space_with_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (x : word_loc β) (y : state α C F)
    (k termdep : Nat) (l : HOL.num_map (word_loc α)) (ls : Option Nat)
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (po : Option (Nat → Nat → Prop))
    (xs : List (stack_frame α))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  has_space x ({y with clock := k}) = has_space x y ∧ has_space x ({y with compile := c}) = has_space x y ∧
  has_space x ({y with compile_oracle := co}) = has_space x y ∧ has_space x ({y with code := code}) = has_space x y ∧
  has_space x ({y with termdep := termdep}) = has_space x y ∧ has_space x ({y with locals := l}) = has_space x y ∧
  has_space x ({y with locals_size := ls}) = has_space x y ∧ has_space x ({y with stack := xs}) = has_space x y ∧
  has_space x ({y with ptr_eq_oracle := po}) = has_space x y ∧ has_space x ({y with ptr_eq_rel := prel}) = has_space x y := by
  simp only [has_space, get_store, and_self]
/- HOL4: gc x = SOME y ⇒ y.clock = x.clock /\ y.ffi = x.ffi /\ y.code = x.code /\ y.be = x.be /\ y.code_buffer = x.code_buffer /\ y.data_buffer = x.data_buffer /\ y.compile = x.compile /\ y.handler = x.handler /\ y.compile_oracle = x.compile_oracle /\ y.locals_size = x.locals_size /\ y.stack_limit = x.stack_limit /\ y.stack_max = x.stack_max /\ y.stack_size = x.stack_size /\ y.ptr_eq_oracle = x.ptr_eq_oracle /\ y.ptr_eq_rel = x.ptr_eq_rel -/
theorem gc_const {α C F : Type} [Nonempty C] [Nonempty F] (x y : state α C F) :
  gc x = some y → y.clock = x.clock ∧ y.ffi = x.ffi ∧ y.code = x.code ∧ (y.be ↔ x.be) ∧
  y.code_buffer = x.code_buffer ∧ y.data_buffer = x.data_buffer ∧ y.compile = x.compile ∧
  y.handler = x.handler ∧ y.compile_oracle = x.compile_oracle ∧ y.locals_size = x.locals_size ∧
  y.stack_limit = x.stack_limit ∧ y.stack_max = x.stack_max ∧ y.stack_size = x.stack_size ∧
  y.ptr_eq_oracle = x.ptr_eq_oracle ∧ y.ptr_eq_rel = x.ptr_eq_rel := by
  intro h
  unfold gc at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      simp
/- HOL4: gc (x with clock := k) = OPTION_MAP (λs. s with clock := k) (gc x) /\ gc (x with compile := c) = OPTION_MAP (λs. s with compile := c) (gc x) /\ gc (x with compile_oracle := co) = OPTION_MAP (λs. s with compile_oracle := co) (gc x) /\ gc (x with code := code) = OPTION_MAP (λs. s with code := code) (gc x) /\ gc (x with permute := perm) = OPTION_MAP (λs. s with permute := perm) (gc x) /\ gc (x with ptr_eq_oracle := po) = OPTION_MAP (λs. s with ptr_eq_oracle := po) (gc x) /\ gc (x with ptr_eq_rel := prel) = OPTION_MAP (λs. s with ptr_eq_rel := prel) (gc x) /\ gc (x with termdep := t) = OPTION_MAP (λs. s with termdep := t) (gc x) /\ gc (x with locals := l) = OPTION_MAP (λs. s with locals := l) (gc x) /\ gc (x with locals_size := ls) = OPTION_MAP (λs. s with locals_size := ls) (gc x) -/
theorem gc_with_const {α C F : Type} [Nonempty C] [Nonempty F] (x : state α C F)
    (k t : Nat) (ls : Option Nat)
    (l : HOL.num_map (word_loc α))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  gc ({x with clock := k}) = HOL.OPTION_MAP (fun s => {s with clock := k}) (gc x) ∧
  gc ({x with compile := c}) = HOL.OPTION_MAP (fun s => {s with compile := c}) (gc x) ∧
  gc ({x with compile_oracle := co}) = HOL.OPTION_MAP (fun s => {s with compile_oracle := co}) (gc x) ∧
  gc ({x with code := code}) = HOL.OPTION_MAP (fun s => {s with code := code}) (gc x) ∧
  gc ({x with permute := perm}) = HOL.OPTION_MAP (fun s => {s with permute := perm}) (gc x) ∧
  gc ({x with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_oracle := po}) (gc x) ∧
  gc ({x with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun s : state α C F => {s with ptr_eq_rel := prel}) (gc x) ∧
  gc ({x with termdep := t}) = HOL.OPTION_MAP (fun s : state α C F => {s with termdep := t}) (gc x) ∧
  gc ({x with locals := l}) = HOL.OPTION_MAP (fun s : state α C F => {s with locals := l}) (gc x) ∧
  gc ({x with locals_size := ls}) = HOL.OPTION_MAP (fun s : state α C F => {s with locals_size := ls}) (gc x) := by
  unfold gc
  dsimp only
  split
  · simp_all [HOL.OPTION_MAP]
  · split <;> simp_all [HOL.OPTION_MAP]
/- HOL4: alloc c names s = (r,s') ⇒ s'.clock = s.clock /\ s'.ffi = s.ffi /\ s'.code = s.code /\ s'.be = s.be /\ s'.code_buffer = s.code_buffer /\ s'.data_buffer = s.data_buffer /\ s'.compile = s.compile /\ s'.compile_oracle = s.compile_oracle /\ s'.stack_limit = s.stack_limit /\ s'.stack_size = s.stack_size /\ s'.ptr_eq_oracle = s.ptr_eq_oracle /\ s'.ptr_eq_rel = s.ptr_eq_rel -/
theorem alloc_const {α C F : Type} [Nonempty C] [Nonempty F]
    (c : HOL.word α) (names : wordLang.cutsets) (s s' : state α C F)
    (r : Option (result α)) (h : alloc c names s = (r,s')) :
  s'.clock = s.clock ∧ s'.ffi = s.ffi ∧ s'.code = s.code ∧ (s'.be ↔ s.be) ∧
  s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.compile = s.compile ∧
  s'.compile_oracle = s.compile_oracle ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_size = s.stack_size ∧
  s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel := by
  obtain ⟨k1, k2⟩ := Aux.M12PartC.alloc_keep c names s
  rw [h] at k1 k2
  rw [Aux.M12PartC.alloc_form] at h
  cases h
  and_intros <;> first | exact k1 | exact k2 | rfl
/- HOL4: alloc x names s = (res,t) ⇒ t.ptr_eq_oracle = s.ptr_eq_oracle /\ t.ptr_eq_rel = s.ptr_eq_rel /\ t.code = s.code /\ t.code_buffer = s.code_buffer /\ t.data_buffer = s.data_buffer /\ t.gc_fun = s.gc_fun /\ t.mdomain = s.mdomain /\ t.sh_mdomain = s.sh_mdomain /\ t.be = s.be /\ t.compile = s.compile /\ t.compile_oracle = s.compile_oracle /\ t.stack_limit = s.stack_limit /\ t.stack_size = s.stack_size -/
theorem alloc_code_gc_fun_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : HOL.word α) (names : wordLang.cutsets) (s t : state α C F)
    (res : Option (result α)) (h : alloc x names s = (res,t)) :
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.ptr_eq_rel = s.ptr_eq_rel ∧ t.code = s.code ∧
  t.code_buffer = s.code_buffer ∧ t.data_buffer = s.data_buffer ∧ t.gc_fun = s.gc_fun ∧
  t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ (t.be ↔ s.be) ∧
  t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle ∧ t.stack_limit = s.stack_limit ∧
  t.stack_size = s.stack_size := by
  obtain ⟨_, k2⟩ := Aux.M12PartC.alloc_keep x names s
  rw [h] at k2
  rw [Aux.M12PartC.alloc_form] at h
  cases h
  and_intros <;> first | exact k2 | rfl
/- HOL4: alloc c names (s with clock := k) = (I ## (λs. s with clock := k)) (alloc c names s) /\ alloc c names (s with termdep := t) = (I ## (λs. s with termdep := t)) (alloc c names s) /\ alloc c names (s with code := code) = (I ## (λs. s with code := code)) (alloc c names s) /\ alloc c names (s with compile_oracle := compile_oracle) = (I ## (λs. s with compile_oracle := compile_oracle)) (alloc c names s) /\ alloc c names (s with compile := comp) = (I ## (λs. s with compile := comp)) (alloc c names s) /\ alloc c names (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (alloc c names s) /\ alloc c names (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (alloc c names s) -/
theorem alloc_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (c : HOL.word α) (names : wordLang.cutsets) (s : state α C F)
    (k t : Nat) (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (compile_oracle : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (comp : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  alloc c names ({s with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (alloc c names s) ∧
  alloc c names ({s with termdep := t}) = HOL.PAIR_MAP id (fun s => {s with termdep := t}) (alloc c names s) ∧
  alloc c names ({s with code := code}) = HOL.PAIR_MAP id (fun s => {s with code := code}) (alloc c names s) ∧
  alloc c names ({s with compile_oracle := compile_oracle}) = HOL.PAIR_MAP id (fun s => {s with compile_oracle := compile_oracle}) (alloc c names s) ∧
  alloc c names ({s with compile := comp}) = HOL.PAIR_MAP id (fun s => {s with compile := comp}) (alloc c names s) ∧
  alloc c names ({s with ptr_eq_oracle := po}) = HOL.PAIR_MAP id (fun s => {s with ptr_eq_oracle := po}) (alloc c names s) ∧
  alloc c names ({s with ptr_eq_rel := prel}) = HOL.PAIR_MAP id (fun s => {s with ptr_eq_rel := prel}) (alloc c names s) := by
  and_intros <;>
    (refine (Aux.M12PartC.alloc_form c names _).trans ?_
     rw [Aux.M12PartC.alloc_form c names s]
     rfl)
/- HOL4: get_fp_var x (y with locals := l) = get_fp_var x y /\ get_fp_var x (y with locals_size := ls) = get_fp_var x y /\ get_fp_var x (y with store := store) = get_fp_var x y /\ get_fp_var x (y with stack := xs) = get_fp_var x y /\ get_fp_var x (y with stack_limit := sl) = get_fp_var x y /\ get_fp_var x (y with stack_max := sm) = get_fp_var x y /\ get_fp_var x (y with stack_size := ssize) = get_fp_var x y /\ get_fp_var x (y with memory := m) = get_fp_var x y /\ get_fp_var x (y with mdomain := md) = get_fp_var x y /\ get_fp_var x (y with sh_mdomain := smd) = get_fp_var x y /\ get_fp_var x (y with permute := p) = get_fp_var x y /\ get_fp_var x (y with ptr_eq_oracle := po) = get_fp_var x y /\ get_fp_var x (y with ptr_eq_rel := prel) = get_fp_var x y /\ get_fp_var x (y with compile := c) = get_fp_var x y /\ get_fp_var x (y with compile_oracle := co) = get_fp_var x y /\ get_fp_var x (y with code_buffer := cb) = get_fp_var x y /\ get_fp_var x (y with data_buffer := db) = get_fp_var x y /\ get_fp_var x (y with gc_fun := g) = get_fp_var x y /\ get_fp_var x (y with handler := hd) = get_fp_var x y /\ get_fp_var x (y with clock := clk) = get_fp_var x y /\ get_fp_var x (y with termdep := tdep) = get_fp_var x y /\ get_fp_var x (y with code := cd) = get_fp_var x y /\ get_fp_var x (y with be := b) = get_fp_var x y /\ get_fp_var x (y with ffi := ffi) = get_fp_var x y -/
theorem get_fp_var_with_const {α C F G : Type} [Nonempty C] [Nonempty F]
    (x : Nat) (y : state α C F) : ∀ l ls store xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  get_fp_var x ({y with locals := l}) = get_fp_var x y ∧ get_fp_var x ({y with locals_size := ls}) = get_fp_var x y ∧
  get_fp_var x ({y with store := store}) = get_fp_var x y ∧ get_fp_var x ({y with stack := xs}) = get_fp_var x y ∧
  get_fp_var x ({y with stack_limit := sl}) = get_fp_var x y ∧ get_fp_var x ({y with stack_max := sm}) = get_fp_var x y ∧
  get_fp_var x ({y with stack_size := ssize}) = get_fp_var x y ∧ get_fp_var x ({y with memory := m}) = get_fp_var x y ∧
  get_fp_var x ({y with mdomain := md}) = get_fp_var x y ∧ get_fp_var x ({y with sh_mdomain := smd}) = get_fp_var x y ∧
  get_fp_var x ({y with permute := p}) = get_fp_var x y ∧ get_fp_var x ({y with ptr_eq_oracle := po}) = get_fp_var x y ∧
  get_fp_var x ({y with ptr_eq_rel := prel}) = get_fp_var x y ∧ get_fp_var x ({y with compile := c}) = get_fp_var x y ∧
  get_fp_var x ({y with compile_oracle := co}) = get_fp_var x y ∧ get_fp_var x ({y with code_buffer := cb}) = get_fp_var x y ∧
  get_fp_var x ({y with data_buffer := db}) = get_fp_var x y ∧ get_fp_var x ({y with gc_fun := g}) = get_fp_var x y ∧
  get_fp_var x ({y with handler := hd}) = get_fp_var x y ∧ get_fp_var x ({y with clock := clk}) = get_fp_var x y ∧
  get_fp_var x ({y with termdep := tdep}) = get_fp_var x y ∧ get_fp_var x ({y with code := cd}) = get_fp_var x y ∧
  get_fp_var x ({y with be := b}) = get_fp_var x y ∧ get_fp_var x ({y with ffi := ffi} : state α C G) = get_fp_var x y := by
  intros; and_intros <;> rfl
/- HOL4: (set_fp_var x y z).locals = z.locals ∧ (set_fp_var x y z).locals_size = z.locals_size ∧ (set_fp_var x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧ (set_fp_var x y z).ptr_eq_rel = z.ptr_eq_rel ∧ (set_fp_var x y z).store = z.store ∧ (set_fp_var x y z).stack = z.stack ∧ (set_fp_var x y z).stack_limit = z.stack_limit ∧ (set_fp_var x y z).stack_max = z.stack_max ∧ (set_fp_var x y z).stack_size = z.stack_size ∧ (set_fp_var x y z).memory = z.memory ∧ (set_fp_var x y z).mdomain = z.mdomain ∧ (set_fp_var x y z).sh_mdomain = z.sh_mdomain ∧ (set_fp_var x y z).permute = z.permute ∧ (set_fp_var x y z).compile = z.compile ∧ (set_fp_var x y z).compile_oracle = z.compile_oracle ∧ (set_fp_var x y z).code_buffer = z.code_buffer ∧ (set_fp_var x y z).data_buffer = z.data_buffer ∧ (set_fp_var x y z).gc_fun = z.gc_fun ∧ (set_fp_var x y z).handler = z.handler ∧ (set_fp_var x y z).clock = z.clock ∧ (set_fp_var x y z).termdep = z.termdep ∧ (set_fp_var x y z).code = z.code ∧ ((set_fp_var x y z).be ⇔ z.be) ∧ (set_fp_var x y z).ffi = z.ffi -/
theorem set_fp_var_const {α C F : Type} [Nonempty C] [Nonempty F] (x : Nat) (y : word64) (z : state α C F) :
  (set_fp_var x y z).locals = z.locals ∧ (set_fp_var x y z).locals_size = z.locals_size ∧
  (set_fp_var x y z).ptr_eq_oracle = z.ptr_eq_oracle ∧ (set_fp_var x y z).ptr_eq_rel = z.ptr_eq_rel ∧
  (set_fp_var x y z).store = z.store ∧ (set_fp_var x y z).stack = z.stack ∧ (set_fp_var x y z).stack_limit = z.stack_limit ∧
  (set_fp_var x y z).stack_max = z.stack_max ∧ (set_fp_var x y z).stack_size = z.stack_size ∧ (set_fp_var x y z).memory = z.memory ∧
  (set_fp_var x y z).mdomain = z.mdomain ∧ (set_fp_var x y z).sh_mdomain = z.sh_mdomain ∧ (set_fp_var x y z).permute = z.permute ∧
  (set_fp_var x y z).compile = z.compile ∧ (set_fp_var x y z).compile_oracle = z.compile_oracle ∧
  (set_fp_var x y z).code_buffer = z.code_buffer ∧ (set_fp_var x y z).data_buffer = z.data_buffer ∧
  (set_fp_var x y z).gc_fun = z.gc_fun ∧ (set_fp_var x y z).handler = z.handler ∧ (set_fp_var x y z).clock = z.clock ∧
  (set_fp_var x y z).termdep = z.termdep ∧ (set_fp_var x y z).code = z.code ∧ ((set_fp_var x y z).be ↔ z.be) ∧
  (set_fp_var x y z).ffi = z.ffi := by
  simp only [set_fp_var, and_self, iff_self]
/- HOL4: set_fp_var x y (z with locals := l) = set_fp_var x y z with locals := l ∧ set_fp_var x y (z with locals_size := ls) = set_fp_var x y z with locals_size := ls ∧ set_fp_var x y (z with store := store) = set_fp_var x y z with store := store ∧ set_fp_var x y (z with stack := xs) = set_fp_var x y z with stack := xs ∧ set_fp_var x y (z with stack_limit := sl) = set_fp_var x y z with stack_limit := sl ∧ set_fp_var x y (z with stack_max := sm) = set_fp_var x y z with stack_max := sm ∧ set_fp_var x y (z with stack_size := ssize) = set_fp_var x y z with stack_size := ssize ∧ set_fp_var x y (z with memory := m) = set_fp_var x y z with memory := m ∧ set_fp_var x y (z with mdomain := md) = set_fp_var x y z with mdomain := md ∧ set_fp_var x y (z with sh_mdomain := smd) = set_fp_var x y z with sh_mdomain := smd ∧ set_fp_var x y (z with permute := p) = set_fp_var x y z with permute := p ∧ set_fp_var x y (z with ptr_eq_oracle := po) = set_fp_var x y z with ptr_eq_oracle := po ∧ set_fp_var x y (z with ptr_eq_rel := prel) = set_fp_var x y z with ptr_eq_rel := prel ∧ set_fp_var x y (z with compile := c) = set_fp_var x y z with compile := c ∧ set_fp_var x y (z with compile_oracle := co) = set_fp_var x y z with compile_oracle := co ∧ set_fp_var x y (z with code_buffer := cb) = set_fp_var x y z with code_buffer := cb ∧ set_fp_var x y (z with data_buffer := db) = set_fp_var x y z with data_buffer := db ∧ set_fp_var x y (z with gc_fun := g) = set_fp_var x y z with gc_fun := g ∧ set_fp_var x y (z with handler := hd) = set_fp_var x y z with handler := hd ∧ set_fp_var x y (z with clock := clk) = set_fp_var x y z with clock := clk ∧ set_fp_var x y (z with termdep := tdep) = set_fp_var x y z with termdep := tdep ∧ set_fp_var x y (z with code := cd) = set_fp_var x y z with code := cd ∧ set_fp_var x y (z with be := b) = set_fp_var x y z with be := b ∧ set_fp_var x y (z with ffi := ffi) = set_fp_var x y z with ffi := ffi -/
theorem set_fp_var_with_const {α C F G : Type} [Nonempty C] [Nonempty F] (x : Nat) (y : word64) (z : state α C F) : ∀ l ls store xs sl sm ssize m md smd p po prel c co cb db g hd clk tdep cd b (ffi : ffi.ffi_state G),
  set_fp_var x y ({z with locals := l}) = {set_fp_var x y z with locals := l} ∧ set_fp_var x y ({z with locals_size := ls}) = {set_fp_var x y z with locals_size := ls} ∧
  set_fp_var x y ({z with store := store}) = {set_fp_var x y z with store := store} ∧ set_fp_var x y ({z with stack := xs}) = {set_fp_var x y z with stack := xs} ∧
  set_fp_var x y ({z with stack_limit := sl}) = {set_fp_var x y z with stack_limit := sl} ∧ set_fp_var x y ({z with stack_max := sm}) = {set_fp_var x y z with stack_max := sm} ∧
  set_fp_var x y ({z with stack_size := ssize}) = {set_fp_var x y z with stack_size := ssize} ∧ set_fp_var x y ({z with memory := m}) = {set_fp_var x y z with memory := m} ∧
  set_fp_var x y ({z with mdomain := md}) = {set_fp_var x y z with mdomain := md} ∧ set_fp_var x y ({z with sh_mdomain := smd}) = {set_fp_var x y z with sh_mdomain := smd} ∧
  set_fp_var x y ({z with permute := p}) = {set_fp_var x y z with permute := p} ∧ set_fp_var x y ({z with ptr_eq_oracle := po}) = {set_fp_var x y z with ptr_eq_oracle := po} ∧
  set_fp_var x y ({z with ptr_eq_rel := prel}) = {set_fp_var x y z with ptr_eq_rel := prel} ∧ set_fp_var x y ({z with compile := c}) = {set_fp_var x y z with compile := c} ∧
  set_fp_var x y ({z with compile_oracle := co}) = {set_fp_var x y z with compile_oracle := co} ∧ set_fp_var x y ({z with code_buffer := cb}) = {set_fp_var x y z with code_buffer := cb} ∧
  set_fp_var x y ({z with data_buffer := db}) = {set_fp_var x y z with data_buffer := db} ∧ set_fp_var x y ({z with gc_fun := g}) = {set_fp_var x y z with gc_fun := g} ∧
  set_fp_var x y ({z with handler := hd}) = {set_fp_var x y z with handler := hd} ∧ set_fp_var x y ({z with clock := clk}) = {set_fp_var x y z with clock := clk} ∧
  set_fp_var x y ({z with termdep := tdep}) = {set_fp_var x y z with termdep := tdep} ∧ set_fp_var x y ({z with code := cd}) = {set_fp_var x y z with code := cd} ∧
  set_fp_var x y ({z with be := b}) = {set_fp_var x y z with be := b} ∧
  set_fp_var x y ({z with ffi := ffi} : state α C G) = ({set_fp_var x y z with ffi := ffi} : state α C G) := by
  intros; and_intros <;> rfl
/- HOL4: mem_load x (y with locals := l) = mem_load x y /\ mem_load x (y with termdep := td) = mem_load x y /\ mem_load x (y with clock := k) = mem_load x y /\ mem_load x (y with stack := xs) = mem_load x y /\ mem_load x (y with permute := perm) = mem_load x y /\ mem_load x (y with ptr_eq_oracle := po) = mem_load x y /\ mem_load x (y with ptr_eq_rel := prel) = mem_load x y /\ mem_load x (y with code := c) = mem_load x y /\ mem_load x (y with compile_oracle := co) = mem_load x y /\ mem_load x (y with compile := cc) = mem_load x y -/
theorem mem_load_with_const {α C F : Type} [Nonempty C] [Nonempty F] (x : HOL.word α) (y : state α C F)
    (xs : List (stack_frame α))
    (k td : Nat) (l : HOL.num_map (word_loc α)) (perm : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop)) (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (c : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (cc : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
  mem_load x ({y with locals := l}) = mem_load x y ∧ mem_load x ({y with termdep := td}) = mem_load x y ∧
  mem_load x ({y with clock := k}) = mem_load x y ∧ mem_load x ({y with stack := xs}) = mem_load x y ∧
  mem_load x ({y with permute := perm}) = mem_load x y ∧ mem_load x ({y with ptr_eq_oracle := po}) = mem_load x y ∧
  mem_load x ({y with ptr_eq_rel := prel}) = mem_load x y ∧ mem_load x ({y with code := c}) = mem_load x y ∧
  mem_load x ({y with compile_oracle := co}) = mem_load x y ∧ mem_load x ({y with compile := cc}) = mem_load x y := by
  simp [mem_load]
/- HOL4: mem_store x y z = SOME a ⇒ a.locals = z.locals /\ a.clock = z.clock /\ a.be = z.be /\ a.gc_fun = z.gc_fun /\ a.mdomain = z.mdomain /\ a.sh_mdomain = z.sh_mdomain /\ a.ffi = z.ffi /\ a.handler = z.handler /\ a.code = z.code /\ a.code_buffer = z.code_buffer /\ a.data_buffer = z.data_buffer /\ a.compile = z.compile /\ a.compile_oracle = z.compile_oracle /\ a.stack = z.stack /\ a.locals_size = z.locals_size /\ a.stack_limit = z.stack_limit /\ a.stack_max = z.stack_max /\ a.stack_size = z.stack_size /\ a.ptr_eq_oracle = z.ptr_eq_oracle /\ a.ptr_eq_rel = z.ptr_eq_rel -/
theorem mem_store_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : HOL.word α) (y : word_loc α) (z a : state α C F) (h : mem_store x y z = some a) :
  a.locals = z.locals ∧ a.clock = z.clock ∧ (a.be ↔ z.be) ∧ a.gc_fun = z.gc_fun ∧
  a.mdomain = z.mdomain ∧ a.sh_mdomain = z.sh_mdomain ∧ a.ffi = z.ffi ∧ a.handler = z.handler ∧
  a.code = z.code ∧ a.code_buffer = z.code_buffer ∧ a.data_buffer = z.data_buffer ∧
  a.compile = z.compile ∧ a.compile_oracle = z.compile_oracle ∧ a.stack = z.stack ∧
  a.locals_size = z.locals_size ∧ a.stack_limit = z.stack_limit ∧ a.stack_max = z.stack_max ∧
  a.stack_size = z.stack_size ∧ a.ptr_eq_oracle = z.ptr_eq_oracle ∧ a.ptr_eq_rel = z.ptr_eq_rel := by
  unfold mem_store at h
  split at h
  · cases h
    simp
  · contradiction
/- HOL4: mem_store x z (y with locals := l) = OPTION_MAP (λs. s with locals := l) (mem_store x z y) /\ mem_store x z (y with clock := k) = OPTION_MAP (λs. s with clock := k) (mem_store x z y) /\ mem_store x z (y with code := code) = OPTION_MAP (λs. s with code := code) (mem_store x z y) /\ mem_store x z (y with compile := c) = OPTION_MAP (λs. s with compile := c) (mem_store x z y) /\ mem_store x z (y with compile_oracle := co) = OPTION_MAP (λs. s with compile_oracle := co) (mem_store x z y) /\ mem_store x z (y with permute := perm) = OPTION_MAP (λs. s with permute := perm) (mem_store x z y) /\ mem_store x z (y with ptr_eq_oracle := po) = OPTION_MAP (λs. s with ptr_eq_oracle := po) (mem_store x z y) /\ mem_store x z (y with ptr_eq_rel := prel) = OPTION_MAP (λs. s with ptr_eq_rel := prel) (mem_store x z y) /\ mem_store x z (y with stack := xs) = OPTION_MAP (λs. s with stack := xs) (mem_store x z y) -/
theorem mem_store_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : HOL.word α) (z : word_loc α) (y : state α C F)
    (xs : List (stack_frame α)) (k : Nat) (l : HOL.num_map (word_loc α))
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  mem_store x z ({y with locals := l}) = HOL.OPTION_MAP (fun s => {s with locals := l}) (mem_store x z y) ∧
  mem_store x z ({y with clock := k}) = HOL.OPTION_MAP (fun s => {s with clock := k}) (mem_store x z y) ∧
  mem_store x z ({y with code := code}) = HOL.OPTION_MAP (fun s => {s with code := code}) (mem_store x z y) ∧
  mem_store x z ({y with compile := c}) = HOL.OPTION_MAP (fun s => {s with compile := c}) (mem_store x z y) ∧
  mem_store x z ({y with compile_oracle := co}) = HOL.OPTION_MAP (fun s => {s with compile_oracle := co}) (mem_store x z y) ∧
  mem_store x z ({y with permute := perm}) = HOL.OPTION_MAP (fun s => {s with permute := perm}) (mem_store x z y) ∧
  mem_store x z ({y with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_oracle := po}) (mem_store x z y) ∧
  mem_store x z ({y with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_rel := prel}) (mem_store x z y) ∧
  mem_store x z ({y with stack := xs}) = HOL.OPTION_MAP (fun s => {s with stack := xs}) (mem_store x z y) := by
  by_cases h : y.mdomain x <;> simp [mem_store, h, HOL.OPTION_MAP]
/- HOL4: assign x y z = SOME a ⇒ a.code = z.code /\ a.code_buffer = z.code_buffer /\ a.data_buffer = z.data_buffer /\ a.compile = z.compile /\ a.compile_oracle = z.compile_oracle /\ a.clock = z.clock /\ a.ffi = z.ffi /\ a.handler = z.handler /\ a.stack = z.stack /\ a.locals_size = z.locals_size /\ a.stack_limit = z.stack_limit /\ a.stack_max = z.stack_max /\ a.stack_size = z.stack_size /\ a.ptr_eq_oracle = z.ptr_eq_oracle /\ a.ptr_eq_rel = z.ptr_eq_rel -/
theorem assign_const_full {α C F : Type} [Nonempty C] [Nonempty F]
    (x : Nat) (y : wordLang.exp) (z a : state α C F) (h : assign x y z = some a) :
  a.code = z.code ∧ a.code_buffer = z.code_buffer ∧ a.data_buffer = z.data_buffer ∧
  a.compile = z.compile ∧ a.compile_oracle = z.compile_oracle ∧ a.clock = z.clock ∧ a.ffi = z.ffi ∧
  a.handler = z.handler ∧ a.stack = z.stack ∧ a.locals_size = z.locals_size ∧ a.stack_limit = z.stack_limit ∧
  a.stack_max = z.stack_max ∧ a.stack_size = z.stack_size ∧ a.ptr_eq_oracle = z.ptr_eq_oracle ∧ a.ptr_eq_rel = z.ptr_eq_rel := by
  unfold assign at h
  cases he : word_exp z y <;> simp only [he, Option.map_none, Option.map_some] at h
  · contradiction
  · cases h
    simp [set_var]
/- HOL4: assign x y z = SOME a ⇒ a.clock = z.clock /\ a.ffi = z.ffi -/
theorem assign_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : Nat) (y : wordLang.exp) (z a : state α C F) (h : assign x y z = some a) :
  a.clock = z.clock ∧ a.ffi = z.ffi := by
  unfold assign at h
  cases he : word_exp z y <;> simp only [he, Option.map_none, Option.map_some] at h
  · contradiction
  · cases h
    simp [set_var]
/- HOL4: assign x y (z with clock := k) = OPTION_MAP (λs. s with clock := k) (assign x y z) /\ assign x y (z with code := code) = OPTION_MAP (λs. s with code := code) (assign x y z) /\ assign x y (z with compile := c) = OPTION_MAP (λs. s with compile := c) (assign x y z) /\ assign x y (z with compile_oracle := co) = OPTION_MAP (λs. s with compile_oracle := co) (assign x y z) /\ assign x y (z with permute := perm) = OPTION_MAP (λs. s with permute := perm) (assign x y z) /\ assign x y (z with ptr_eq_oracle := po) = OPTION_MAP (λs. s with ptr_eq_oracle := po) (assign x y z) /\ assign x y (z with ptr_eq_rel := prel) = OPTION_MAP (λs. s with ptr_eq_rel := prel) (assign x y z) /\ assign x y (z with stack := xs) = OPTION_MAP (λs. s with stack := xs) (assign x y z) -/
theorem assign_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : Nat) (y : wordLang.exp) (z : state α C F)
    (xs : List (stack_frame α)) (k : Nat) (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  assign x y ({z with clock := k}) = HOL.OPTION_MAP (fun s => {s with clock := k}) (assign x y z) ∧
  assign x y ({z with code := code}) = HOL.OPTION_MAP (fun s => {s with code := code}) (assign x y z) ∧
  assign x y ({z with compile := c}) = HOL.OPTION_MAP (fun s => {s with compile := c}) (assign x y z) ∧
  assign x y ({z with compile_oracle := co}) = HOL.OPTION_MAP (fun s => {s with compile_oracle := co}) (assign x y z) ∧
  assign x y ({z with permute := perm}) = HOL.OPTION_MAP (fun s => {s with permute := perm}) (assign x y z) ∧
  assign x y ({z with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_oracle := po}) (assign x y z) ∧
  assign x y ({z with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_rel := prel}) (assign x y z) ∧
  assign x y ({z with stack := xs}) = HOL.OPTION_MAP (fun s => {s with stack := xs}) (assign x y z) := by
  and_intros <;>
    (refine (Aux.M12PartC.assign_form x y _).trans ?_
     rw [Aux.M12PartC.assign_form x y z]
     show Option.map _ (assign x y (Aux.M12PartC.instN z)) = _
     cases assign x y (Aux.M12PartC.instN z) <;> rfl)
/- HOL4: inst i (s with clock := k) = OPTION_MAP (λs. s with clock := k) (inst i s) /\
  inst i (s with code := code) = OPTION_MAP (λs. s with code := code) (inst i s) /\
  inst i (s with compile := c) = OPTION_MAP (λs. s with compile := c) (inst i s) /\
  inst i (s with compile_oracle := co) = OPTION_MAP (λs. s with compile_oracle := co) (inst i s) /\
  inst i (s with permute := perm) = OPTION_MAP (λs. s with permute := perm) (inst i s) /\
  inst i (s with ptr_eq_oracle := po) = OPTION_MAP (λs. s with ptr_eq_oracle := po) (inst i s) /\
  inst i (s with ptr_eq_rel := prel) = OPTION_MAP (λs. s with ptr_eq_rel := prel) (inst i s) /\
  inst i (s with stack := xs) = OPTION_MAP (λs. s with stack := xs) (inst i s) -/
theorem inst_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (i : asm.inst) (s : state α C F) (k : Nat)
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (xs : List (stack_frame α)) :
  inst i ({s with clock := k}) = HOL.OPTION_MAP (fun s => {s with clock := k}) (inst i s) ∧
  inst i ({s with code := code}) = HOL.OPTION_MAP (fun s => {s with code := code}) (inst i s) ∧
  inst i ({s with compile := c}) = HOL.OPTION_MAP (fun s => {s with compile := c}) (inst i s) ∧
  inst i ({s with compile_oracle := co}) = HOL.OPTION_MAP (fun s => {s with compile_oracle := co}) (inst i s) ∧
  inst i ({s with permute := perm}) = HOL.OPTION_MAP (fun s => {s with permute := perm}) (inst i s) ∧
  inst i ({s with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_oracle := po}) (inst i s) ∧
  inst i ({s with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_rel := prel}) (inst i s) ∧
  inst i ({s with stack := xs}) = HOL.OPTION_MAP (fun s => {s with stack := xs}) (inst i s) := by
  and_intros <;>
    (refine (Aux.M12PartC.inst_form i _).trans ?_
     rw [Aux.M12PartC.inst_form i s]
     show Option.map _ (inst i (Aux.M12PartC.instN s)) = _
     cases inst i (Aux.M12PartC.instN s) <;> rfl)
/- HOL4: inst i s = SOME s' ⇒ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.clock = s.clock ∧ s'.ffi = s.ffi ∧ s'.handler = s.handler ∧ s'.stack = s.stack ∧ s'.locals_size = s.locals_size ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ s'.stack_size = s.stack_size ∧ s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel -/
theorem inst_const_full {α C F : Type} [Nonempty C] [Nonempty F]
    (i : asm.inst) (s s' : state α C F) : inst i s = some s' →
  s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
  s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.clock = s.clock ∧
  s'.ffi = s.ffi ∧ s'.handler = s.handler ∧ s'.stack = s.stack ∧ s'.locals_size = s.locals_size ∧
  s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ s'.stack_size = s.stack_size ∧
  s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel := by
  intro h
  rw [Aux.M12PartC.inst_form, Option.map_eq_some_iff] at h
  obtain ⟨t, _, rfl⟩ := h
  and_intros <;> rfl
/- HOL4: inst i s = SOME t ⇒ s.ptr_eq_oracle = t.ptr_eq_oracle /\ s.ptr_eq_rel = t.ptr_eq_rel /\ s.code = t.code /\ s.gc_fun = t.gc_fun /\ s.sh_mdomain = t.sh_mdomain /\ s.mdomain = t.mdomain /\ s.be = t.be ∧ s.compile = t.compile ∧ s.stack_size = t.stack_size ∧ s.stack_limit = t.stack_limit -/
theorem inst_code_gc_fun_const {α C F : Type} [Nonempty C] [Nonempty F]
    (i : asm.inst) (s t : state α C F) : inst i s = some t →
  s.ptr_eq_oracle = t.ptr_eq_oracle ∧ s.ptr_eq_rel = t.ptr_eq_rel ∧ s.code = t.code ∧
  s.gc_fun = t.gc_fun ∧ s.sh_mdomain = t.sh_mdomain ∧ s.mdomain = t.mdomain ∧
  (s.be ↔ t.be) ∧ s.compile = t.compile ∧ s.stack_size = t.stack_size ∧ s.stack_limit = t.stack_limit := by
  intro h
  rw [Aux.M12PartC.inst_form, Option.map_eq_some_iff] at h
  obtain ⟨t, _, rfl⟩ := h
  and_intros <;> rfl
/- HOL4: inst i s = SOME s' ⇒ s'.clock = s.clock ∧ s'.ffi = s.ffi -/
theorem inst_const {α C F : Type} [Nonempty C] [Nonempty F]
    (i : asm.inst) (s s' : state α C F) : inst i s = some s' → s'.clock = s.clock ∧ s'.ffi = s.ffi := by
  intro h
  rw [Aux.M12PartC.inst_form, Option.map_eq_some_iff] at h
  obtain ⟨t, _, rfl⟩ := h
  and_intros <;> rfl
/- HOL4: jump_exc s = SOME (s',y) ⇒ s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.be = s.be ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.clock = s.clock ∧ s'.ffi = s.ffi ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ s'.stack_size = s.stack_size -/
theorem jump_exc_const {α C F : Type} [Nonempty C] [Nonempty F]
    (s s' : state α C F) (y : Nat × Nat) : jump_exc s = some (s',y) →
  s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ (s'.be ↔ s.be) ∧
  s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
  s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
  s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.clock = s.clock ∧
  s'.ffi = s.ffi ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ s'.stack_size = s.stack_size := by
  intro h
  unfold jump_exc at h
  split at h
  · split at h
    · cases h
      and_intros <;> rfl
    · cases h
  · cases h
/- HOL4: jump_exc (s with clock := k) = OPTION_MAP (λ(s,t). (s with clock := k,t)) (jump_exc s) /\ jump_exc (s with permute := perm) = OPTION_MAP (λ(s,t). (s with permute := perm,t)) (jump_exc s) /\ jump_exc (s with ptr_eq_oracle := po) = OPTION_MAP (λ(s,t). (s with ptr_eq_oracle := po,t)) (jump_exc s) /\ jump_exc (s with ptr_eq_rel := prel) = OPTION_MAP (λ(s,t). (s with ptr_eq_rel := prel,t)) (jump_exc s) /\ jump_exc (s with compile_oracle := co) = OPTION_MAP (λ(s,t). (s with compile_oracle := co,t)) (jump_exc s) -/
theorem jump_exc_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (k : Nat) (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
  jump_exc ({s with clock := k}) = HOL.OPTION_MAP (fun q => ({q.1 with clock := k}, q.2)) (jump_exc s) ∧
  jump_exc ({s with permute := perm}) = HOL.OPTION_MAP (fun q => ({q.1 with permute := perm}, q.2)) (jump_exc s) ∧
  jump_exc ({s with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun q => ({q.1 with ptr_eq_oracle := po}, q.2)) (jump_exc s) ∧
  jump_exc ({s with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun q => ({q.1 with ptr_eq_rel := prel}, q.2)) (jump_exc s) ∧
  jump_exc ({s with compile_oracle := co}) = HOL.OPTION_MAP (fun q => ({q.1 with compile_oracle := co}, q.2)) (jump_exc s) := by
  unfold jump_exc
  dsimp only
  and_intros <;>
    (split
     · split <;> rfl
     · rfl)
/- HOL4: sh_mem_set_var r v s = (x,s') ==> s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧ s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ s'.be = s.be ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ (r = NONE ==> s'.ffi = s.ffi) ∧ (r = SOME (FFI_final outcome) ==> s'.ffi = s.ffi) ∧ (r = NONE ==> s'.locals_size = s.locals_size) ∧ (r = SOME (FFI_return f l) ==> s'.locals_size = s.locals_size) ∧ (r = NONE ==> s'.stack_max = s.stack_max) ∧ (r = SOME (FFI_return f l) ==> s'.stack_max = s.stack_max) ∧ (r = NONE ==> s'.stack_size = s.stack_size) ∧ (r = SOME (FFI_return f l) ==> s'.stack_size = s.stack_size) -/
theorem sh_mem_set_var_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (r : Option (ffi.ffi_result F)) (v : Nat) (s : state α C F)
    (x : Option (result β)) (s' : state α C F) (outcome : ffi.final_event)
    (f : ffi.ffi_state F) (l : List word8)
    (h : sh_mem_set_var r v s = (x, s')) :
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧
    s'.clock = s.clock ∧ s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧
    (s'.be ↔ s.be) ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧
    s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧
    s'.data_buffer = s.data_buffer ∧ s'.permute = s.permute ∧ s'.handler = s.handler ∧
    s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧
    (r = none → s'.ffi = s.ffi) ∧
    (r = some (.FFI_final outcome) → s'.ffi = s.ffi) ∧
    (r = none → s'.locals_size = s.locals_size) ∧
    (r = some (.FFI_return f l) → s'.locals_size = s.locals_size) ∧
    (r = none → s'.stack_max = s.stack_max) ∧
    (r = some (.FFI_return f l) → s'.stack_max = s.stack_max) ∧
    (r = none → s'.stack_size = s.stack_size) ∧
    (r = some (.FFI_return f l) → s'.stack_size = s.stack_size) := by
  rcases r with _ | r
  · cases h; and_intros <;> intros <;> rfl
  · cases r <;> simp only [sh_mem_set_var, Aux.M12PartC.flush_true] at h <;> cases h <;>
      and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
/- HOL4: sh_mem_store ad v s = (res,s') ==> s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧ s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ s'.be = s.be ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ (res = SOME Error ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.stack_max = s.stack_max) ∧ (res = SOME Error ==> s'.stack_max = s.stack_max) ∧ (res = NONE ==> s'.stack_size = s.stack_size) ∧ (res = SOME Error ==> s'.stack_size = s.stack_size) -/
theorem sh_mem_store_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (ad v : HOL.word α) (s s' : state α C F) (res : Option (result β))
    (h : sh_mem_store ad v s = (res, s')) :
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧
    s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ (s'.be ↔ s.be) ∧
    s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
    s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
    s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧
    (res = some .Error → s'.locals_size = s.locals_size) ∧ (res = none → s'.locals_size = s.locals_size) ∧
    (res = none → s'.stack_max = s.stack_max) ∧ (res = some .Error → s'.stack_max = s.stack_max) ∧
    (res = none → s'.stack_size = s.stack_size) ∧ (res = some .Error → s'.stack_size = s.stack_size) := by
  unfold sh_mem_store at h
  simp only [Aux.M12PartC.flush_true] at h
  split at h
  · split at h <;> cases h <;>
      and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
  · cases h; and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
/- HOL4: sh_mem_store_byte ad v s = (res,s') ==> s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧ s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ s'.be = s.be ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ (res = SOME Error ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.stack_max = s.stack_max) ∧ (res = SOME Error ==> s'.stack_max = s.stack_max) ∧ (res = NONE ==> s'.stack_size = s.stack_size) ∧ (res = SOME Error ==> s'.stack_size = s.stack_size) -/
theorem sh_mem_store_byte_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (ad v : HOL.word α) (s s' : state α C F) (res : Option (result β))
    (h : sh_mem_store_byte ad v s = (res, s')) :
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧
    s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ (s'.be ↔ s.be) ∧
    s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
    s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
    s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧
    (res = some .Error → s'.locals_size = s.locals_size) ∧ (res = none → s'.locals_size = s.locals_size) ∧
    (res = none → s'.stack_max = s.stack_max) ∧ (res = some .Error → s'.stack_max = s.stack_max) ∧
    (res = none → s'.stack_size = s.stack_size) ∧ (res = some .Error → s'.stack_size = s.stack_size) := by
  unfold sh_mem_store_byte at h
  simp only [Aux.M12PartC.flush_true] at h
  split at h
  · split at h <;> cases h <;>
      and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
  · cases h; and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
/- HOL4: sh_mem_store16 ad v s = (res,s') ==> s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧ s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ s'.be = s.be ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ (res = SOME Error ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.stack_max = s.stack_max) ∧ (res = SOME Error ==> s'.stack_max = s.stack_max) ∧ (res = NONE ==> s'.stack_size = s.stack_size) ∧ (res = SOME Error ==> s'.stack_size = s.stack_size) -/
theorem sh_mem_store16_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (ad v : HOL.word α) (s s' : state α C F) (res : Option (result β))
    (h : sh_mem_store16 ad v s = (res, s')) :
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧
    s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ (s'.be ↔ s.be) ∧
    s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
    s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
    s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧
    (res = some .Error → s'.locals_size = s.locals_size) ∧ (res = none → s'.locals_size = s.locals_size) ∧
    (res = none → s'.stack_max = s.stack_max) ∧ (res = some .Error → s'.stack_max = s.stack_max) ∧
    (res = none → s'.stack_size = s.stack_size) ∧ (res = some .Error → s'.stack_size = s.stack_size) := by
  unfold sh_mem_store16 at h
  simp only [Aux.M12PartC.flush_true] at h
  split at h
  · split at h <;> cases h <;>
      and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
  · cases h; and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
/- HOL4: sh_mem_store32 ad v s = (res,s') ==> s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧ s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ s'.be = s.be ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s'.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧ (res = SOME Error ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.locals_size = s.locals_size) ∧ (res = NONE ==> s'.stack_max = s.stack_max) ∧ (res = SOME Error ==> s'.stack_max = s.stack_max) ∧ (res = NONE ==> s'.stack_size = s.stack_size) ∧ (res = SOME Error ==> s'.stack_size = s.stack_size) -/
theorem sh_mem_store32_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (ad v : HOL.word α) (s s' : state α C F) (res : Option (result β))
    (h : sh_mem_store32 ad v s = (res, s')) :
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ s'.clock = s.clock ∧
    s'.compile_oracle = s.compile_oracle ∧ s'.compile = s.compile ∧ (s'.be ↔ s.be) ∧
    s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
    s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
    s'.permute = s.permute ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max ∧
    (res = some .Error → s'.locals_size = s.locals_size) ∧ (res = none → s'.locals_size = s.locals_size) ∧
    (res = none → s'.stack_max = s.stack_max) ∧ (res = some .Error → s'.stack_max = s.stack_max) ∧
    (res = none → s'.stack_size = s.stack_size) ∧ (res = some .Error → s'.stack_size = s.stack_size) := by
  unfold sh_mem_store32 at h
  simp only [Aux.M12PartC.flush_true] at h
  split at h
  · split at h <;> cases h <;>
      and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
  · cases h; and_intros <;> first | rfl | (intro h; first | rfl | (exfalso; simp at h))
/- HOL4: share_inst op v c s = (res,s') ⇒ s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ (s'.be ⇔ s.be) ∧ s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧ s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧ s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.permute = s.permute ∧ s'.clock = s.clock ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max -/
theorem share_inst_const {α β C F : Type} [Nonempty C] [Nonempty F]
    (op : asm.memop) (v : Nat) (c : HOL.word α) (s s' : state α C F)
    (res : Option (result β)) (h : share_inst op v c s = (res, s')) :
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ (s'.be ↔ s.be) ∧
    s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
    s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
    s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.permute = s.permute ∧
    s'.clock = s.clock ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max := by
  have key : ∀ r : Option (ffi.ffi_result F), sh_mem_set_var r v s = (res, s') →
      s'.ptr_eq_oracle = s.ptr_eq_oracle ∧ s'.ptr_eq_rel = s.ptr_eq_rel ∧ (s'.be ↔ s.be) ∧
      s'.gc_fun = s.gc_fun ∧ s'.mdomain = s.mdomain ∧ s'.sh_mdomain = s.sh_mdomain ∧
      s'.code = s.code ∧ s'.code_buffer = s.code_buffer ∧ s'.data_buffer = s.data_buffer ∧
      s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.permute = s.permute ∧
      s'.clock = s.clock ∧ s'.handler = s.handler ∧ s'.stack_limit = s.stack_limit ∧ s'.stack_max = s.stack_max := by
    intro r h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩ :=
      sh_mem_set_var_const r v s res s' default s.ffi [] h
    exact ⟨h1,h2,h6,h7,h8,h9,h10,h11,h12,h5,h4,h13,h3,h14,h15,h16⟩
  cases op <;> simp only [share_inst] at h
  · exact key _ h
  · exact key _ h
  · exact key _ h
  · exact key _ h
  · split at h
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩ := sh_mem_store_const _ _ _ _ _ h
      exact ⟨h1,h2,h6,h7,h8,h9,h10,h11,h12,h5,h4,h13,h3,h14,h15,h16⟩
    · cases h; and_intros <;> rfl
  · split at h
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩ := sh_mem_store_byte_const _ _ _ _ _ h
      exact ⟨h1,h2,h6,h7,h8,h9,h10,h11,h12,h5,h4,h13,h3,h14,h15,h16⟩
    · cases h; and_intros <;> rfl
  · split at h
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩ := sh_mem_store16_const _ _ _ _ _ h
      exact ⟨h1,h2,h6,h7,h8,h9,h10,h11,h12,h5,h4,h13,h3,h14,h15,h16⟩
    · cases h; and_intros <;> rfl
  · split at h
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,_⟩ := sh_mem_store32_const _ _ _ _ _ h
      exact ⟨h1,h2,h6,h7,h8,h9,h10,h11,h12,h5,h4,h13,h3,h14,h15,h16⟩
    · cases h; and_intros <;> rfl
/- HOL4: sh_mem_set_var res v (s with permute := p) = (I ## (λs. s with permute := p)) (sh_mem_set_var res v s) ∧
  sh_mem_set_var res v (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (sh_mem_set_var res v s) ∧
  sh_mem_set_var res v (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (sh_mem_set_var res v s) ∧
  sh_mem_set_var res v (s with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_set_var res v s) ∧
  sh_mem_set_var res v (s with compile_oracle := co) = (I ## (λs. s with compile_oracle := co)) (sh_mem_set_var res v s) -/
theorem sh_mem_set_var_with_const {α β γ δ ε ζ C F : Type} [Nonempty C] [Nonempty F]
    (res : Option (ffi.ffi_result F)) (v k : Nat) (s : state α C F) (p : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
    sh_mem_set_var res v ({s with permute := p}) = (fun q : Option (result β) × state α C F => (q.1, {q.2 with permute := p})) (sh_mem_set_var res v s) ∧
    sh_mem_set_var res v ({s with ptr_eq_oracle := po}) = (fun q : Option (result γ) × state α C F => (q.1, {q.2 with ptr_eq_oracle := po})) (sh_mem_set_var res v s) ∧
    sh_mem_set_var res v ({s with ptr_eq_rel := prel}) = (fun q : Option (result δ) × state α C F => (q.1, {q.2 with ptr_eq_rel := prel})) (sh_mem_set_var res v s) ∧
    sh_mem_set_var res v ({s with clock := k}) = (fun q : Option (result ε) × state α C F => (q.1, {q.2 with clock := k})) (sh_mem_set_var res v s) ∧
    sh_mem_set_var res v ({s with compile_oracle := co}) = (fun q : Option (result ζ) × state α C F => (q.1, {q.2 with compile_oracle := co})) (sh_mem_set_var res v s) := by
  rcases res with _ | r
  · and_intros <;> rfl
  · cases r <;> simp only [sh_mem_set_var, Aux.M12PartC.flush_true] <;> and_intros <;>
      first | rfl | trivial
/- HOL4: sh_mem_load a (s with locals := l) = sh_mem_load a s ∧ sh_mem_load a (s with permute := p) = sh_mem_load a s ∧
  sh_mem_load a (s with ptr_eq_oracle := po) = sh_mem_load a s ∧ sh_mem_load a (s with ptr_eq_rel := prel) = sh_mem_load a s ∧
  sh_mem_load a (s with clock := k) = sh_mem_load a s ∧ sh_mem_load a (s with stack := xs) = sh_mem_load a s -/
theorem sh_mem_load_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (a : HOL.word α) (s : state α C F) (l : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (k : Nat) (xs : List (stack_frame α)) :
    sh_mem_load a ({s with locals := l}) = sh_mem_load a s ∧ sh_mem_load a ({s with permute := p}) = sh_mem_load a s ∧
    sh_mem_load a ({s with ptr_eq_oracle := po}) = sh_mem_load a s ∧ sh_mem_load a ({s with ptr_eq_rel := prel}) = sh_mem_load a s ∧
    sh_mem_load a ({s with clock := k}) = sh_mem_load a s ∧ sh_mem_load a ({s with stack := xs}) = sh_mem_load a s := by
  simp [sh_mem_load]
/- HOL4: sh_mem_load_byte a (s with locals := l) = sh_mem_load_byte a s ∧ sh_mem_load_byte a (s with permute := p) = sh_mem_load_byte a s ∧
  sh_mem_load_byte a (s with ptr_eq_oracle := po) = sh_mem_load_byte a s ∧ sh_mem_load_byte a (s with ptr_eq_rel := prel) = sh_mem_load_byte a s ∧
  sh_mem_load_byte a (s with clock := k) = sh_mem_load_byte a s ∧ sh_mem_load_byte a (s with stack := xs) = sh_mem_load_byte a s -/
theorem sh_mem_load_byte_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (a : HOL.word α) (s : state α C F) (l : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (k : Nat) (xs : List (stack_frame α)) :
    sh_mem_load_byte a ({s with locals := l}) = sh_mem_load_byte a s ∧ sh_mem_load_byte a ({s with permute := p}) = sh_mem_load_byte a s ∧
    sh_mem_load_byte a ({s with ptr_eq_oracle := po}) = sh_mem_load_byte a s ∧ sh_mem_load_byte a ({s with ptr_eq_rel := prel}) = sh_mem_load_byte a s ∧
    sh_mem_load_byte a ({s with clock := k}) = sh_mem_load_byte a s ∧ sh_mem_load_byte a ({s with stack := xs}) = sh_mem_load_byte a s := by
  simp [sh_mem_load_byte]
/- HOL4: sh_mem_load16 a (s with locals := l) = sh_mem_load16 a s ∧ sh_mem_load16 a (s with permute := p) = sh_mem_load16 a s ∧
  sh_mem_load16 a (s with ptr_eq_oracle := po) = sh_mem_load16 a s ∧ sh_mem_load16 a (s with ptr_eq_rel := prel) = sh_mem_load16 a s ∧
  sh_mem_load16 a (s with clock := k) = sh_mem_load16 a s ∧ sh_mem_load16 a (s with stack := xs) = sh_mem_load16 a s -/
theorem sh_mem_load16_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (a : HOL.word α) (s : state α C F) (l : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (k : Nat) (xs : List (stack_frame α)) :
    sh_mem_load16 a ({s with locals := l}) = sh_mem_load16 a s ∧ sh_mem_load16 a ({s with permute := p}) = sh_mem_load16 a s ∧
    sh_mem_load16 a ({s with ptr_eq_oracle := po}) = sh_mem_load16 a s ∧ sh_mem_load16 a ({s with ptr_eq_rel := prel}) = sh_mem_load16 a s ∧
    sh_mem_load16 a ({s with clock := k}) = sh_mem_load16 a s ∧ sh_mem_load16 a ({s with stack := xs}) = sh_mem_load16 a s := by
  simp [sh_mem_load16]
/- HOL4: sh_mem_load32 a (s with locals := l) = sh_mem_load32 a s ∧ sh_mem_load32 a (s with permute := p) = sh_mem_load32 a s ∧
  sh_mem_load32 a (s with ptr_eq_oracle := po) = sh_mem_load32 a s ∧ sh_mem_load32 a (s with ptr_eq_rel := prel) = sh_mem_load32 a s ∧
  sh_mem_load32 a (s with clock := k) = sh_mem_load32 a s ∧ sh_mem_load32 a (s with stack := xs) = sh_mem_load32 a s -/
theorem sh_mem_load32_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (a : HOL.word α) (s : state α C F) (l : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop)
    (k : Nat) (xs : List (stack_frame α)) :
    sh_mem_load32 a ({s with locals := l}) = sh_mem_load32 a s ∧ sh_mem_load32 a ({s with permute := p}) = sh_mem_load32 a s ∧
    sh_mem_load32 a ({s with ptr_eq_oracle := po}) = sh_mem_load32 a s ∧ sh_mem_load32 a ({s with ptr_eq_rel := prel}) = sh_mem_load32 a s ∧
    sh_mem_load32 a ({s with clock := k}) = sh_mem_load32 a s ∧ sh_mem_load32 a ({s with stack := xs}) = sh_mem_load32 a s := by
  simp [sh_mem_load32]
/- HOL4: sh_mem_store a w (s with permute := p) = (I ## (λs. s with permute := p)) (sh_mem_store a w s) ∧ sh_mem_store a w (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (sh_mem_store a w s) ∧ sh_mem_store a w (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (sh_mem_store a w s) ∧ sh_mem_store a w (s with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store a w s) -/
theorem sh_mem_store_with_const {α β γ δ ε C F : Type} [Nonempty C] [Nonempty F]
    (a w : HOL.word α) (s : state α C F) (p : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) (k : Nat) :
    sh_mem_store a w ({s with permute := p}) = (fun q : Option (result β) × state α C F => (q.1, {q.2 with permute := p})) (sh_mem_store a w s) ∧
    sh_mem_store a w ({s with ptr_eq_oracle := po}) = (fun q : Option (result γ) × state α C F => (q.1, {q.2 with ptr_eq_oracle := po})) (sh_mem_store a w s) ∧
    sh_mem_store a w ({s with ptr_eq_rel := prel}) = (fun q : Option (result δ) × state α C F => (q.1, {q.2 with ptr_eq_rel := prel})) (sh_mem_store a w s) ∧
    sh_mem_store a w ({s with clock := k}) = (fun q : Option (result ε) × state α C F => (q.1, {q.2 with clock := k})) (sh_mem_store a w s) := by
  simp only [sh_mem_store, Aux.M12PartC.flush_true]
  and_intros <;> (split <;> first | rfl | (split <;> rfl))
/- HOL4: sh_mem_store_byte a w (s with permute := p) = (I ## (λs. s with permute := p)) (sh_mem_store_byte a w s) ∧ sh_mem_store_byte a w (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (sh_mem_store_byte a w s) ∧ sh_mem_store_byte a w (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (sh_mem_store_byte a w s) ∧ sh_mem_store_byte a w (s with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store_byte a w s) -/
theorem sh_mem_store_byte_with_const {α β γ δ ε C F : Type} [Nonempty C] [Nonempty F]
    (a w : HOL.word α) (s : state α C F) (p : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) (k : Nat) :
    sh_mem_store_byte a w ({s with permute := p}) = (fun q : Option (result β) × state α C F => (q.1, {q.2 with permute := p})) (sh_mem_store_byte a w s) ∧
    sh_mem_store_byte a w ({s with ptr_eq_oracle := po}) = (fun q : Option (result γ) × state α C F => (q.1, {q.2 with ptr_eq_oracle := po})) (sh_mem_store_byte a w s) ∧
    sh_mem_store_byte a w ({s with ptr_eq_rel := prel}) = (fun q : Option (result δ) × state α C F => (q.1, {q.2 with ptr_eq_rel := prel})) (sh_mem_store_byte a w s) ∧
    sh_mem_store_byte a w ({s with clock := k}) = (fun q : Option (result ε) × state α C F => (q.1, {q.2 with clock := k})) (sh_mem_store_byte a w s) := by
  simp only [sh_mem_store_byte, Aux.M12PartC.flush_true]
  and_intros <;> (split <;> first | rfl | (split <;> rfl))
/- HOL4: sh_mem_store16 a w (s with permute := p) = (I ## (λs. s with permute := p)) (sh_mem_store16 a w s) ∧ sh_mem_store16 a w (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (sh_mem_store16 a w s) ∧ sh_mem_store16 a w (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (sh_mem_store16 a w s) ∧ sh_mem_store16 a w (s with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store16 a w s) -/
theorem sh_mem_store16_with_const {α β γ δ ε C F : Type} [Nonempty C] [Nonempty F]
    (a w : HOL.word α) (s : state α C F) (p : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) (k : Nat) :
    sh_mem_store16 a w ({s with permute := p}) = (fun q : Option (result β) × state α C F => (q.1, {q.2 with permute := p})) (sh_mem_store16 a w s) ∧
    sh_mem_store16 a w ({s with ptr_eq_oracle := po}) = (fun q : Option (result γ) × state α C F => (q.1, {q.2 with ptr_eq_oracle := po})) (sh_mem_store16 a w s) ∧
    sh_mem_store16 a w ({s with ptr_eq_rel := prel}) = (fun q : Option (result δ) × state α C F => (q.1, {q.2 with ptr_eq_rel := prel})) (sh_mem_store16 a w s) ∧
    sh_mem_store16 a w ({s with clock := k}) = (fun q : Option (result ε) × state α C F => (q.1, {q.2 with clock := k})) (sh_mem_store16 a w s) := by
  simp only [sh_mem_store16, Aux.M12PartC.flush_true]
  and_intros <;> (split <;> first | rfl | (split <;> rfl))
/- HOL4: sh_mem_store32 a w (s with permute := p) = (I ## (λs. s with permute := p)) (sh_mem_store32 a w s) ∧ sh_mem_store32 a w (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (sh_mem_store32 a w s) ∧ sh_mem_store32 a w (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (sh_mem_store32 a w s) ∧ sh_mem_store32 a w (s with clock := k) = (I ## (λs. s with clock := k)) (sh_mem_store32 a w s) -/
theorem sh_mem_store32_with_const {α β γ δ ε C F : Type} [Nonempty C] [Nonempty F]
    (a w : HOL.word α) (s : state α C F) (p : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) (k : Nat) :
    sh_mem_store32 a w ({s with permute := p}) = (fun q : Option (result β) × state α C F => (q.1, {q.2 with permute := p})) (sh_mem_store32 a w s) ∧
    sh_mem_store32 a w ({s with ptr_eq_oracle := po}) = (fun q : Option (result γ) × state α C F => (q.1, {q.2 with ptr_eq_oracle := po})) (sh_mem_store32 a w s) ∧
    sh_mem_store32 a w ({s with ptr_eq_rel := prel}) = (fun q : Option (result δ) × state α C F => (q.1, {q.2 with ptr_eq_rel := prel})) (sh_mem_store32 a w s) ∧
    sh_mem_store32 a w ({s with clock := k}) = (fun q : Option (result ε) × state α C F => (q.1, {q.2 with clock := k})) (sh_mem_store32 a w s) := by
  simp only [sh_mem_store32, Aux.M12PartC.flush_true]
  and_intros <;> (split <;> first | rfl | (split <;> rfl))
/- HOL4: share_inst op v c (s with permute := p) = (I ## (λs. s with permute := p)) (share_inst op v c s) ∧ share_inst op v c (s with ptr_eq_oracle := po) = (I ## (λs. s with ptr_eq_oracle := po)) (share_inst op v c s) ∧ share_inst op v c (s with ptr_eq_rel := prel) = (I ## (λs. s with ptr_eq_rel := prel)) (share_inst op v c s) ∧ share_inst op v c (s with clock := k) = (I ## (λs. s with clock := k)) (share_inst op v c s) ∧ share_inst op v c (s with compile_oracle := co) = (I ## (λs. s with compile_oracle := co)) (share_inst op v c s) -/
theorem share_inst_with_const {α β γ δ ε ζ C F : Type} [Nonempty C] [Nonempty F]
    (op : asm.memop) (v : Nat) (c : HOL.word α) (s : state α C F) (p : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) (k : Nat)
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
    share_inst op v c ({s with permute := p}) = (fun q : Option (result β) × state α C F => (q.1, {q.2 with permute := p})) (share_inst op v c s) ∧
    share_inst op v c ({s with ptr_eq_oracle := po}) = (fun q : Option (result γ) × state α C F => (q.1, {q.2 with ptr_eq_oracle := po})) (share_inst op v c s) ∧
    share_inst op v c ({s with ptr_eq_rel := prel}) = (fun q : Option (result δ) × state α C F => (q.1, {q.2 with ptr_eq_rel := prel})) (share_inst op v c s) ∧
    share_inst op v c ({s with clock := k}) = (fun q : Option (result ε) × state α C F => (q.1, {q.2 with clock := k})) (share_inst op v c s) ∧
    share_inst op v c ({s with compile_oracle := co}) = (fun q : Option (result ζ) × state α C F => (q.1, {q.2 with compile_oracle := co})) (share_inst op v c s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases op with
    | Load => exact (sh_mem_set_var_with_const (γ := β) (δ := β) (ε := β) (ζ := β) (sh_mem_load c s) v k s p po prel co).1
    | Load8 => exact (sh_mem_set_var_with_const (γ := β) (δ := β) (ε := β) (ζ := β) (sh_mem_load_byte c s) v k s p po prel co).1
    | Load16 => exact (sh_mem_set_var_with_const (γ := β) (δ := β) (ε := β) (ζ := β) (sh_mem_load16 c s) v k s p po prel co).1
    | Load32 => exact (sh_mem_set_var_with_const (γ := β) (δ := β) (ε := β) (ζ := β) (sh_mem_load32 c s) v k s p po prel co).1
    | Store =>
      simp only [share_inst, get_var]
      split
      · exact (sh_mem_store_with_const (γ := β) (δ := β) (ε := β) c _ s p po prel k).1
      · rfl
    | Store8 =>
      simp only [share_inst, get_var]
      split
      · exact (sh_mem_store_byte_with_const (γ := β) (δ := β) (ε := β) c _ s p po prel k).1
      · rfl
    | Store16 =>
      simp only [share_inst, get_var]
      split
      · exact (sh_mem_store16_with_const (γ := β) (δ := β) (ε := β) c _ s p po prel k).1
      · rfl
    | Store32 =>
      simp only [share_inst, get_var]
      split
      · exact (sh_mem_store32_with_const (γ := β) (δ := β) (ε := β) c _ s p po prel k).1
      · rfl
  all_goals
    (refine (Aux.M12PartC.share_inst_form op v c _).trans ?_
     rw [Aux.M12PartC.share_inst_form op v c s]
     rfl)
/- HOL4: cut_state x (z with clock := k) = OPTION_MAP (λs. s with clock := k) (cut_state x z) ∧ cut_state x (z with code := code) = OPTION_MAP (λs. s with code := code) (cut_state x z) ∧ cut_state x (z with compile := c) = OPTION_MAP (λs. s with compile := c) (cut_state x z) ∧ cut_state x (z with compile_oracle := co) = OPTION_MAP (λs. s with compile_oracle := co) (cut_state x z) ∧ cut_state x (z with permute := perm) = OPTION_MAP (λs. s with permute := perm) (cut_state x z) ∧ cut_state x (z with ptr_eq_oracle := po) = OPTION_MAP (λs. s with ptr_eq_oracle := po) (cut_state x z) ∧ cut_state x (z with ptr_eq_rel := prel) = OPTION_MAP (λs. s with ptr_eq_rel := prel) (cut_state x z) ∧ cut_state x (z with stack := xs) = OPTION_MAP (λs. s with stack := xs) (cut_state x z) -/
theorem cut_state_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : wordLang.cutsets) (z : state α C F) (k : Nat) (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) (xs : List (stack_frame α)) :
    cut_state x ({z with clock := k}) = HOL.OPTION_MAP (fun s => {s with clock := k}) (cut_state x z) ∧
    cut_state x ({z with code := code}) = HOL.OPTION_MAP (fun s => {s with code := code}) (cut_state x z) ∧
    cut_state x ({z with compile := c}) = HOL.OPTION_MAP (fun s => {s with compile := c}) (cut_state x z) ∧
    cut_state x ({z with compile_oracle := co}) = HOL.OPTION_MAP (fun s => {s with compile_oracle := co}) (cut_state x z) ∧
    cut_state x ({z with permute := perm}) = HOL.OPTION_MAP (fun s => {s with permute := perm}) (cut_state x z) ∧
    cut_state x ({z with ptr_eq_oracle := po}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_oracle := po}) (cut_state x z) ∧
    cut_state x ({z with ptr_eq_rel := prel}) = HOL.OPTION_MAP (fun s => {s with ptr_eq_rel := prel}) (cut_state x z) ∧
    cut_state x ({z with stack := xs}) = HOL.OPTION_MAP (fun s => {s with stack := xs}) (cut_state x z) := by
  unfold cut_state
  dsimp only
  cases cut_env x z.locals <;> (and_intros <;> rfl)
/- HOL4: cut_state x s = SOME s' ⇒ ∃l. s' = s with locals := l -/
theorem cut_state_const {α C F : Type} [Nonempty C] [Nonempty F] (x : wordLang.cutsets) (s s' : state α C F) :
    cut_state x s = some s' → ∃ l, s' = {s with locals := l} := by
  unfold cut_state
  cases h : cut_env x s.locals with
  | none => simp [h]
  | some l =>
      simp only [Option.map_some, Option.some.injEq]
      intro hs
      subst s'
      exact ⟨l, rfl⟩
/- HOL4: ∀p s r s'. evaluate (p,s) = (r,s') ⇒ s'.clock = s.clock -/
theorem evaluate_clock_const {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s s' : state α C F) (r : Option (result α)) :
    (match p with
      | .Skip | .Alloc .. | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
      | .OpCurrHeap .. | .Store .. | .Return .. | .Raise .. | .Break .. | .Continue .. | .LocValue ..
      | .Install .. | .DataBufferWrite .. | .FFI .. | .ShareInst .. | .PtrEq .. => True
      | _ => False) →
    evaluate (p,s) = (r,s') → s'.clock = s.clock := by
  intro hp h
  by_cases hl : Aux.M12PartC.isLeaf p
  · rw [Aux.M12PartC.leaf_form p s hl] at h
    cases h; rfl
  · cases p <;> first | exact hp.elim | exact (hl trivial).elim | skip
    · simp only [evaluate] at h
      split at h <;> cases h <;> rfl
    · refine (congrArg (fun q => q.2.clock) h).symm.trans ?_
      exact (Aux.M12PartC.install_clock _ _ _ _ _ _ s).1
    · refine (congrArg (fun q => q.2.clock) h).symm.trans ?_
      exact (Aux.M12PartC.ptreq_clock _ _ _ _ _ s).1
/- HOL4: ∀p s k. evaluate (p,s with clock := k) = (λ(r,s). (r,s with clock := k)) (evaluate (p,s)) -/
theorem evaluate_clock_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s : state α C F) (k : Nat) :
    (match p with
      | .Skip | .Alloc .. | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
      | .OpCurrHeap .. | .Store .. | .Return .. | .Raise .. | .Break .. | .Continue .. | .LocValue ..
      | .Install .. | .DataBufferWrite .. | .FFI .. | .ShareInst .. | .PtrEq .. => True
      | _ => False) →
    evaluate (p,{s with clock := k}) = (fun q : Option (result α) × state α C F => (q.1,{q.2 with clock := k})) (evaluate (p,s)) := by
  intro hp
  by_cases hl : Aux.M12PartC.isLeaf p
  · refine (Aux.M12PartC.leaf_form p _ hl).trans ?_
    rw [Aux.M12PartC.leaf_form p s hl]
    rfl
  · cases p <;> first | exact hp.elim | exact (hl trivial).elim | skip
    all_goals
      simp only [evaluate, get_var, mem_load_byte_aux]
      repeat' split
      all_goals first | rfl | (exfalso; simp_all; done)
/- HOL4: ∀p s po. evaluate (p,s with ptr_eq_oracle := po) = (λ(r,s). (r,s with ptr_eq_oracle := po)) (evaluate (p,s)) -/
theorem evaluate_ptr_eq_oracle_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s : state α C F) (po : Option (Nat → Nat → Prop)) :
    (match p with
      | .Skip | .Alloc .. | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
      | .OpCurrHeap .. | .Store .. | .Return .. | .Raise .. | .Break .. | .Continue .. | .Tick
      | .LocValue .. | .DataBufferWrite .. | .FFI .. | .ShareInst .. => True
      | _ => False) →
    evaluate (p,{s with ptr_eq_oracle := po}) = (fun q : Option (result α) × state α C F => (q.1,{q.2 with ptr_eq_oracle := po})) (evaluate (p,s)) := by
  intro hp
  by_cases hl : Aux.M12PartC.isLeaf p
  · refine (Aux.M12PartC.leaf_form p _ hl).trans ?_
    rw [Aux.M12PartC.leaf_form p s hl]
    rfl
  · cases p <;> first | exact hp.elim | exact (hl trivial).elim | skip
    all_goals
      simp only [evaluate, Aux.M12PartC.flush_true]
      split <;> rfl
/- HOL4: ∀p s co. evaluate (p,s with compile_oracle := co) = (λ(r,s). (r,s with compile_oracle := co)) (evaluate (p,s)) -/
theorem evaluate_compile_oracle_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s : state α C F) (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
    (match p with
      | .Skip | .Alloc .. | .StoreConsts .. | .Move .. | .Inst .. | .Assign .. | .Get .. | .Set ..
      | .OpCurrHeap .. | .Store .. | .Return .. | .Raise .. | .Break .. | .Continue .. | .Tick
      | .LocValue .. | .DataBufferWrite .. | .FFI .. | .ShareInst .. | .PtrEq .. => True
      | _ => False) →
    evaluate (p,{s with compile_oracle := co}) = (fun q : Option (result α) × state α C F => (q.1,{q.2 with compile_oracle := co})) (evaluate (p,s)) := by
  intro hp
  by_cases hl : Aux.M12PartC.isLeaf p
  · refine (Aux.M12PartC.leaf_form p _ hl).trans ?_
    rw [Aux.M12PartC.leaf_form p s hl]
    rfl
  · cases p <;> first | exact hp.elim | exact (hl trivial).elim | skip
    all_goals
      simp only [evaluate, Aux.M12PartC.flush_true, get_var]
      repeat' split
      all_goals first | rfl | (exfalso; simp_all; done)
/- HOL4: get_var v1 (set_store v2 x s) = get_var v1 s -/
theorem get_var_set_store : get_var v1 (set_store v2 x s) = get_var v1 s := by
  rfl
/- HOL4: get_var v1 (set_fp_var v2 x s) = get_var v1 s -/
theorem get_var_set_fp_var : get_var v1 (set_fp_var v2 x s) = get_var v1 s := by
  rfl
/- HOL4: get_var v1 (set_var v2 x s) = if v1 = v2 then SOME x else get_var v1 s -/
theorem get_var_set_var : get_var v1 (set_var v2 x s) = if v1 = v2 then some x else get_var v1 s := by
  simp [get_var, set_var, Aux.lookup_insert]
/- HOL4: get_var_imm x (y with clock := k) = get_var_imm x y /\ get_var_imm x (y with code := code) = get_var_imm x y /\ get_var_imm x (y with compile := compile) = get_var_imm x y /\ get_var_imm x (y with compile_oracle := compile_oracle) = get_var_imm x y /\ get_var_imm x (y with termdep := td) = get_var_imm x y /\ get_var_imm x (y with stack := xs) = get_var_imm x y /\ get_var_imm x (y with permute := perm) = get_var_imm x y /\ get_var_imm x (y with ptr_eq_oracle := po) = get_var_imm x y /\ get_var_imm x (y with ptr_eq_rel := prel) = get_var_imm x y -/
theorem get_var_imm_with_const {α C F : Type} [Nonempty C] [Nonempty F]
    (x : asm.reg_imm) (y : state α C F) (k td : Nat)
    (code : HOL.num_map (Nat × wordLang.prog × backend_common.metadata))
    (compile : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata))
    (xs : List (stack_frame α)) (perm : Nat → Nat → Nat) (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  get_var_imm x ({y with clock := k}) = get_var_imm x y ∧
  get_var_imm x ({y with code := code}) = get_var_imm x y ∧
  get_var_imm x ({y with compile := compile}) = get_var_imm x y ∧
  get_var_imm x ({y with compile_oracle := co}) = get_var_imm x y ∧
  get_var_imm x ({y with termdep := td}) = get_var_imm x y ∧
  get_var_imm x ({y with stack := xs}) = get_var_imm x y ∧
  get_var_imm x ({y with permute := perm}) = get_var_imm x y ∧
  get_var_imm x ({y with ptr_eq_oracle := po}) = get_var_imm x y ∧
  get_var_imm x ({y with ptr_eq_rel := prel}) = get_var_imm x y := by
  cases x <;> simp [get_var_imm, get_var]
/- HOL4: get_store v1 (set_store v2 x s) = if v1 = v2 then SOME x else get_store v1 s -/
theorem get_store_set_store : get_store v1 (set_store v2 x s) = if v1 = v2 then some x else get_store v1 s := by
  simp [get_store, set_store, HOL.FLOOKUP, HOL.FUPDATE]
/- HOL4: get_fp_var v1 (set_fp_var v2 x s) = if v1 = v2 then SOME x else get_fp_var v1 s -/
theorem get_fp_var_set_fp_var : get_fp_var v1 (set_fp_var v2 x s) = if v1 = v2 then some x else get_fp_var v1 s := by
  simp [get_fp_var, set_fp_var, HOL.FLOOKUP, HOL.FUPDATE]
/- HOL4: ∀p s r s'. evaluate (p,s) = (r,s') ∧ r ≠ SOME TimeOut ⇒ evaluate (p,s with clock := s.clock + extra) = (r,s' with clock := s'.clock + extra) -/
theorem evaluate_add_clock {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s s' : state α C F) (r : Option (result α)) (extra : Nat) :
    evaluate (p,s) = (r,s') ∧ r ≠ some .TimeOut → evaluate (p,{s with clock := s.clock + extra}) = (r,{s' with clock := s'.clock + extra}) := by
  rintro ⟨h, hr⟩
  have e := Aux.M12PartC.ev_shift p s extra 0 (Nat.zero_le _) (by rw [h]; intro h'; exact (hr h').elim)
  rw [h] at e
  exact e
/- HOL4: cont_loop res ⇒ res ≠ SOME TimeOut -/
theorem cont_loop_not_timeout {α : Type} (res : Option (result α)) : cont_loop res → res ≠ some .TimeOut := by
  cases res with
  | none => simp
  | some r => cases r <;> simp [cont_loop]
/- HOL4: evaluate (c,s) = (res,s') ∧ cont_loop res ⇒ ∀extra. evaluate (c,s with clock := s.clock + extra) = (res,s' with clock := s'.clock + extra) -/
theorem evaluate_add_clock_body {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s s' : state α C F) (res : Option (result α)) :
    evaluate (c,s) = (res,s') ∧ cont_loop res → ∀ extra, evaluate (c,{s with clock := s.clock + extra}) = (res,{s' with clock := s'.clock + extra}) := by
  rintro ⟨h, hr⟩ extra
  exact evaluate_add_clock c s s' res extra ⟨h, cont_loop_not_timeout res hr⟩
/- HOL4: ∀prog st res rst. evaluate (prog,st) = (res,rst) ⇒ evaluate (prog,st with clock := st.clock-rst.clock) = (res,rst with clock := 0) -/
theorem evaluate_dec_clock {α C F : Type} [Nonempty C] [Nonempty F]
    (prog : wordLang.prog) (st rst : state α C F) (res : Option (result α)) :
    evaluate (prog,st) = (res,rst) → evaluate (prog,{st with clock := st.clock - rst.clock}) = (res,{rst with clock := 0}) := by
  intro h
  have e := Aux.M12PartC.ev_shift prog st 0 rst.clock (by rw [h]; exact Nat.le_refl _) (fun _ => rfl)
  rw [h] at e
  simp only [Aux.M12PartC.sh, Nat.add_zero, Nat.sub_self] at e
  exact e
/- HOL4: ∀exps s1 res s2. evaluate (exps,s1) = (res,s2) ⇒ s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_io_events_mono {α C F : Type} [Nonempty C] [Nonempty F]
    (exps : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (exps,s1) = (res,s2) → HOL.isPREFIX s1.ffi.io_events s2.ffi.io_events := by
  intro h
  have e := Aux.M12PartC.ev_io exps s1
  rw [h] at e
  exact (Aux.isPREFIX_iff _ _).2 e
/- HOL4: SND c = (λ(a,b). b) c -/
theorem SND_alt_def {α β : Type} (c : α × β) : c.2 = (match c with | (a,b) => b) := by
  rfl
/- HOL4: ∀exps s extra. (SND(evaluate(exps,s))).ffi.io_events ≼ (SND(evaluate(exps,s with clock := s.clock + extra))).ffi.io_events -/
theorem evaluate_add_clock_io_events_mono {α C F : Type} [Nonempty C] [Nonempty F]
    (exps : wordLang.prog) (s : state α C F) (extra : Nat) :
    HOL.isPREFIX (evaluate (exps,s)).2.ffi.io_events (evaluate (exps,{s with clock := s.clock + extra})).2.ffi.io_events := by
  exact (Aux.isPREFIX_iff _ _).2 (Aux.M12PartC.ev_shift_io exps s extra)
/- HOL4: ∀xs s1 vs s2. evaluate (xs,s1) = (vs,s2) ⇒ s1.gc_fun = s2.gc_fun ∧ s1.ptr_eq_rel = s2.ptr_eq_rel ∧ (s1.ptr_eq_oracle = NONE ⇒ s2.ptr_eq_oracle = NONE) ∧ s1.mdomain = s2.mdomain ∧ s1.sh_mdomain = s2.sh_mdomain ∧ (s1.be ⇔ s2.be) ∧ s1.compile = s2.compile ∧ s1.stack_limit = s2.stack_limit -/
theorem evaluate_consts {α C F : Type} [Nonempty C] [Nonempty F]
    (xs : wordLang.prog) (s1 s2 : state α C F) (vs : Option (result α)) :
    evaluate (xs,s1) = (vs,s2) → s1.gc_fun = s2.gc_fun ∧ s1.ptr_eq_rel = s2.ptr_eq_rel ∧
      (s1.ptr_eq_oracle = none → s2.ptr_eq_oracle = none) ∧ s1.mdomain = s2.mdomain ∧ s1.sh_mdomain = s2.sh_mdomain ∧
      (s1.be ↔ s2.be) ∧ s1.compile = s2.compile ∧ s1.stack_limit = s2.stack_limit := by
  intro h
  have e := Aux.M12PartC.ev_cR xs s1
  rw [h] at e
  exact e
/- HOL4: epoch_append t1 t2 ≠ [] -/
theorem epoch_append_not_nil {α : Type} [Nonempty α] (t1 t2 : List (List α)) :
    epoch_append t1 t2 ≠ [] := by
  simp [epoch_append]
/- HOL4: epoch_append [a] t2 = (a ++ HD t2) :: TL t2 -/
theorem epoch_append_SING {α : Type} [Nonempty α] (a : List α) (t2 : List (List α)) :
    epoch_append [a] t2 = (a ++ HOL.HD t2) :: HOL.TL t2 := by
  simp [epoch_append, HOL.FRONT, HOL.LAST, HOL.HD, HOL.TL]
/- HOL4: t1 ≠ [] ⇒ epoch_append (a::t1) t2 = a::epoch_append t1 t2 -/
theorem epoch_append_CONS {α : Type} (a : List α) (t1 t2 : List (List α)) : t1 ≠ [] → epoch_append (a :: t1) t2 = a :: epoch_append t1 t2 := by
  cases t1 with
  | nil => intro h; contradiction
  | cons b bs =>
      simp [epoch_append, HOL.FRONT, HOL.LAST, HOL.HD, HOL.TL, List.append_assoc]
/-- the unfolding equations of `ptr_eq_trace` -/
theorem _root_.Aux.M12PartC.trace_ok {α C F : Type} :
    Aux.M12PartC.TrOK (ptr_eq_trace : wordLang.prog → state α C F → List (List Prop)) where
  leaf := by
    intro p s h
    cases p with
    | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq => exact h.elim
    | _ => rw [ptr_eq_trace] <;> intros <;> contradiction
  tick := by intro s; rw [ptr_eq_trace] <;> intros <;> contradiction
  locv := by intro r l s; rw [ptr_eq_trace] <;> intros <;> contradiction
  ptreq := by intro a b c d e s; rw [ptr_eq_trace]; rfl
  install := by
    intro a b c d e n s
    rw [ptr_eq_trace]
    generalize evaluate (.Install a b c d e n,s) = B
    obtain ⟨r, t⟩ := B
    cases r with
    | none => rfl
    | some r => exact (if_neg (fun h => by cases h)).symm
  mt := by
    intro p s
    rw [ptr_eq_trace]
    dsimp only
    by_cases h0 : s.termdep = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, dif_pos]
      exact Or.inl (by omega)
  seq := by
    intro p q s
    have ck := Aux.M12PartC.evaluate_ck p s
    rw [ptr_eq_trace]
    dsimp only
    revert ck
    generalize evaluate (p,s) = B
    obtain ⟨r, t⟩ := B
    rintro ⟨c1, c2⟩
    dsimp only at c1 c2 ⊢
    rw [dif_pos, dif_pos]
    · rfl
    · right
      refine ⟨c2, ?_⟩
      rcases Nat.lt_or_ge t.clock s.clock with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Nat.le_antisymm c1 h, by simp only [wordLang.prog_size]; omega⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only [wordLang.prog_size]; omega⟩⟩
  ite := by
    intro c r ri p q s
    rw [ptr_eq_trace]
    dsimp only
    rw [dif_pos, dif_pos]
    · rfl
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only [wordLang.prog_size]; omega⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only [wordLang.prog_size]; omega⟩⟩
  loop := by
    intro names body exits s
    rw [ptr_eq_trace]
    dsimp only [cut_state]
    cases cut_env (names,HOL.LN) s.locals with
    | none => rfl
    | some env =>
    have ck := Aux.M12PartC.evaluate_ck body {s with locals := env}
    dsimp only [Option.map_some]
    revert ck
    generalize evaluate (body,{s with locals := env}) = B
    obtain ⟨r, t⟩ := B
    rintro ⟨c1, c2⟩
    dsimp only at c1 c2 ⊢
    have hb : (s.termdep < s.termdep ∨ s.termdep = s.termdep ∧ (s.clock < s.clock ∨ s.clock = s.clock ∧
        wordLang.prog_size body < wordLang.prog_size (.Loop names body exits))) :=
      Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only [wordLang.prog_size]; omega⟩⟩
    by_cases h : cont_loop r ∧ t.clock ≠ 0
    · rw [if_pos h, if_pos h, dif_pos hb, dif_pos]
      · rfl
      · refine Or.inr ⟨c2, Or.inl ?_⟩
        have := h.2
        show t.clock - 1 < s.clock
        omega
    · rw [if_neg h, if_neg h, dif_pos hb]
  calln := by
    intro dest args handler s
    rw [ptr_eq_trace]
    dsimp only [add_ret_loc]
    cases get_vars args s with
    | none => rfl
    | some xs =>
    dsimp only
    by_cases hb : bad_dest_args dest args
    · rw [if_pos hb, if_pos hb]
    rw [if_neg hb, if_neg hb]
    cases find_code dest xs s.code s.stack_size with
    | none => rfl
    | some fc =>
    obtain ⟨args1, callee, ss⟩ := fc
    dsimp only
    by_cases h : handler = none ∧ s.clock ≠ 0
    · rw [if_pos h, if_pos h, dif_pos]
      have := h.2
      exact Or.inr ⟨rfl, Or.inl (by show s.clock - 1 < s.clock; omega)⟩
    · rw [if_neg h, if_neg h]
  calls := by
    intro ns names rh l1 l2 dest args handler s
    rw [ptr_eq_trace]
    dsimp only [add_ret_loc]
    cases get_vars args s with
    | none => rfl
    | some xs =>
    dsimp only
    by_cases hb : bad_dest_args dest args
    · rw [if_pos hb, if_pos hb]
    rw [if_neg hb, if_neg hb]
    cases find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
    | none => rfl
    | some fc =>
    obtain ⟨args1, callee, ss⟩ := fc
    dsimp only
    by_cases hd : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
    · rw [if_pos hd, if_pos hd]
    rw [if_neg hd, if_neg hd]
    cases cut_envs names s.locals with
    | none => rfl
    | some envs =>
    dsimp only
    by_cases h0 : s.clock = 0
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0]
    have ck := Aux.M12PartC.evaluate_ck callee (Aux.M12PartC.callSt args1 ss envs handler s)
    have hc : ((Aux.M12PartC.callSt args1 ss envs handler s).termdep < s.termdep ∨
        (Aux.M12PartC.callSt args1 ss envs handler s).termdep = s.termdep ∧
        ((Aux.M12PartC.callSt args1 ss envs handler s).clock < s.clock ∨
          (Aux.M12PartC.callSt args1 ss envs handler s).clock = s.clock ∧ wordLang.prog_size callee <
            wordLang.prog_size (.Call (some (ns,names,rh,l1,l2)) dest args handler))) :=
      Or.inr ⟨rfl, Or.inl (by show s.clock - 1 < s.clock; omega)⟩
    rw [show call_env args1 ss (push_env envs handler (dec_clock s)) =
      Aux.M12PartC.callSt args1 ss envs handler s from rfl]
    rw [dif_pos hc]
    revert ck
    generalize evaluate (callee,Aux.M12PartC.callSt args1 ss envs handler s) = B
    generalize ptr_eq_trace callee (Aux.M12PartC.callSt args1 ss envs handler s) = b1
    obtain ⟨r, t⟩ := B
    rintro ⟨c1, c2⟩
    have c1 : t.clock ≤ s.clock - 1 := c1
    have c2 : t.termdep = s.termdep := c2
    rcases r with _ | r
    · rfl
    cases r with
    | Result v ys =>
      dsimp only [Aux.M12PartC.trRet]
      by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · rw [if_pos hv, if_pos hv]
      rw [if_neg hv, if_neg hv]
      cases hp : pop_env t with
      | none => rfl
      | some s1 =>
      obtain ⟨p1, p2⟩ := Aux.M12PartC.pop_env_clock hp
      dsimp only
      rw [dif_pos]
      · rfl
      · exact Or.inr ⟨p2.trans c2, Or.inl (by show s1.clock < s.clock; omega)⟩
    | Exception v w =>
      rcases handler with _ | ⟨n', q, l1', l2'⟩
      · rfl
      dsimp only [Aux.M12PartC.trRet]
      rw [dif_pos]
      · rfl
      · exact Or.inr ⟨c2, Or.inl (by show t.clock < s.clock; omega)⟩
    | _ => rfl

theorem _root_.Aux.M12PartC.drop_eq {α β : Type} (tr : List (List α)) (po : Nat → Nat → β) :
    drop_trace tr po = Aux.M12PartC.dtr tr po := by
  induction tr generalizing po with
  | nil => rfl
  | cons b tr ih =>
    rw [drop_trace]
    by_cases h : tr = []
    · subst h
      rw [if_pos rfl]
      funext e k
      by_cases he : e = 0 <;> simp [Aux.M12PartC.dtr, he]
    · rw [if_neg h, ih]
      obtain ⟨xs, c, rfl⟩ := Aux.M12PartC.ne_snoc h
      rw [Aux.M12PartC.dtr_snoc, show b :: (xs ++ [c]) = (b :: xs) ++ [c] from rfl, Aux.M12PartC.dtr_snoc]
      funext e k
      by_cases he : e = 0
      · simp [he]
      · simp only [if_neg he, List.length_cons]
        rw [show xs.length + e + 1 = xs.length + 1 + e from by omega]

theorem _root_.Aux.M12PartC.epoch_lim {α C F : Type} (t : state α C F) (p : wordLang.prog) (i : Nat) :
    ∃ a : Nat → Prop, ∀ k, epoch_prefix (ptr_eq_trace p {t with clock := k}) i a := by
  refine Aux.M12PartC.epf_limit (fun k => ptr_eq_trace p {t with clock := k}) (fun k k' hk => ?_) i
  have h := (Aux.M12PartC.T_clk Aux.M12PartC.trace_ok p {t with clock := k} (k' - k)).1
  have e : Aux.M12PartC.sh (k' - k) 0 {t with clock := k} = {t with clock := k'} := by
    unfold Aux.M12PartC.sh
    rw [show ({t with clock := k} : state α C F).clock + (k' - k) - 0 = k' from by
      show k + (k' - k) - 0 = k'; omega]
  rw [e] at h
  exact h

/- HOL4: t1 ≠ [] ∧ t2 ≠ [] ⇒ LENGTH (epoch_append t1 t2) = LENGTH t1 + LENGTH t2 - 1 -/
theorem epoch_append_LENGTH {α : Type} [Nonempty α] (t1 t2 : List (List α)) :
    t1 ≠ [] ∧ t2 ≠ [] → (epoch_append t1 t2).length = t1.length + t2.length - 1 :=
  fun h => Aux.M12PartC.ea_len h.1 h.2
/- HOL4: shift_seq m (shift_seq n f) = shift_seq (n + m) f -/
theorem shift_seq_shift_seq {α : Type} (m n : Nat) (f : Nat → α) :
    misc.shift_seq m (misc.shift_seq n f) = misc.shift_seq (n + m) f := by
  funext i
  simp [misc.shift_seq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
/- HOL4: shift_seq 0 f = f -/
theorem shift_seq_0 {α : Type} (f : Nat → α) : misc.shift_seq 0 f = f := by
  rfl
/- HOL4: s with compile_oracle := s.compile_oracle = s -/
theorem with_same_compile_oracle {α C F : Type} (s : state α C F) :
    {s with compile_oracle := s.compile_oracle} = s := by
  rfl
/- HOL4: 0 < n ⇒ shift_seq n ((0 =+ x) f) = shift_seq n f -/
theorem shift_seq_UPDATE_0 {α : Type} (n : Nat) (x : α) (f : Nat → α) :
    0 < n → misc.shift_seq n (HOL.UPDATE 0 x f) = misc.shift_seq n f := by
  intro h
  funext i
  exact if_neg (by omega)
/- HOL4: drop_trace [[]] po = po -/
theorem drop_trace_NIL_epoch {α β : Type} (po : Nat → Nat → β) :
    drop_trace ([[]] : List (List α)) po = po := by
  funext e k
  by_cases h : e = 0 <;> simp [drop_trace, h]
/- HOL4: drop_trace [[];[]] po = shift_seq 1 po -/
theorem drop_trace_new_epoch {α β : Type} (po : Nat → Nat → β) :
    drop_trace ([[], []] : List (List α)) po = misc.shift_seq 1 po := by
  funext e k
  by_cases h : e = 0 <;> simp [drop_trace, misc.shift_seq, h]
/- HOL4: ∀p s. ptr_eq_trace p s ≠ [] -/
theorem ptr_eq_trace_not_nil {α C F : Type} [Nonempty C] [Nonempty F] (p : wordLang.prog) (s : state α C F) :
    ptr_eq_trace p s ≠ [] := Aux.M12PartC.T_ne Aux.M12PartC.trace_ok p s
/- HOL4: ∀p s. LENGTH (ptr_eq_trace p s) ≠ 0 -/
theorem ptr_eq_trace_LENGTH_NOT_0 {α C F : Type} [Nonempty C] [Nonempty F] (p : wordLang.prog) (s : state α C F) :
    (ptr_eq_trace p s).length ≠ 0 :=
  fun h => ptr_eq_trace_not_nil p s (List.eq_nil_of_length_eq_zero h)
/- HOL4: ∀t1 t2 po. t1 ≠ [] ∧ t2 ≠ [] ⇒ drop_trace (epoch_append t1 t2) po = drop_trace t2 (drop_trace t1 po) -/
theorem drop_trace_append {α β : Type} (t1 t2 : List (List α)) (po : Nat → Nat → β) :
    t1 ≠ [] ∧ t2 ≠ [] → drop_trace (epoch_append t1 t2) po = drop_trace t2 (drop_trace t1 po) := by
  rintro ⟨h1, h2⟩
  rw [Aux.M12PartC.drop_eq, Aux.M12PartC.drop_eq, Aux.M12PartC.drop_eq]
  exact Aux.M12PartC.dtr_ea h1 h2 po
/- HOL4: trace_agrees [] po -/
theorem trace_agrees_NIL {α : Type} (po : Nat → Nat → α) : trace_agrees [] po := by
  simp [trace_agrees, epoch_prefix]
/- HOL4: trace_agrees (bs::tr) po ⇔ (∀k. k < LENGTH bs ⇒ bs❲k❳ = po 0 k) ∧ trace_agrees tr (shift_seq 1 po) -/
theorem trace_agrees_CONS {α : Type} [Nonempty α] (bs : List α) (tr : List (List α)) (po : Nat → Nat → α) :
  trace_agrees (bs :: tr) po ↔ (∀ k, k < bs.length → HOL.EL k bs = po 0 k) ∧ trace_agrees tr (misc.shift_seq 1 po) := by
  constructor
  · intro h
    have h := (Aux.M12PartC.tag_iff _ _).1 h
    refine ⟨fun k hk => ?_, (Aux.M12PartC.tag_iff _ _).2 fun e l hl k x hx => h (e+1) l hl k x hx⟩
    rw [Aux.EL_eq _ _ hk]
    exact h 0 bs rfl k _ (List.getElem?_eq_getElem hk)
  · rintro ⟨h1, h2⟩
    have h2 := (Aux.M12PartC.tag_iff _ _).1 h2
    refine (Aux.M12PartC.tag_iff _ _).2 fun e l hl k x hx => ?_
    cases e with
    | zero =>
      cases hl
      obtain ⟨hk, h3⟩ := List.getElem?_eq_some_iff.1 hx
      rw [← h1 k hk, Aux.EL_eq _ _ hk, h3]
    | succ e => exact h2 e l hl k x hx
/- HOL4: ∀t1 t2 po. t1 ≠ [] ∧ t2 ≠ [] ∧ trace_agrees (epoch_append t1 t2) po ⇒ trace_agrees t1 po -/
theorem trace_agrees_append1 {α : Type} (t1 t2 : List (List α)) (po : Nat → Nat → α) :
  t1 ≠ [] ∧ t2 ≠ [] ∧ trace_agrees (epoch_append t1 t2) po → trace_agrees t1 po :=
  fun h => Aux.M12PartC.tag_ea1 h.1 h.2.1 h.2.2
/- HOL4: ∀t1 t2 po. t1 ≠ [] ∧ t2 ≠ [] ∧ trace_agrees (epoch_append t1 t2) po ⇒ trace_agrees t2 (drop_trace t1 po) -/
theorem trace_agrees_append2 {α : Type} (t1 t2 : List (List α)) (po : Nat → Nat → α) :
  t1 ≠ [] ∧ t2 ≠ [] ∧ trace_agrees (epoch_append t1 t2) po → trace_agrees t2 (drop_trace t1 po) := by
  rintro ⟨h1, h2, h⟩
  rw [Aux.M12PartC.drop_eq]
  exact Aux.M12PartC.tag_ea2 h1 h2 h
/- HOL4: ∀p s r s'. evaluate (p,s) = (r,s') ∧ s.ptr_eq_oracle = NONE ∧ (∀m dm st w. s.ptr_eq_rel m dm st w w) ⇒ ∀po. trace_agrees (ptr_eq_trace p s) po ⇒ ∃rest. evaluate (p,s with ptr_eq_oracle := SOME po) = (r,s' with ptr_eq_oracle := SOME rest) ∧ (r ≠ SOME Error ⇒ rest = drop_trace (ptr_eq_trace p s) po) -/
theorem ptr_eq_trace_agrees {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s s' : state α C F) (r : Option (result α)) :
    evaluate (p,s) = (r,s') ∧ s.ptr_eq_oracle = none ∧
      (∀ m dm st w, s.ptr_eq_rel m dm st w w) →
      ∀ po, trace_agrees (ptr_eq_trace p s) po →
        ∃ rest, evaluate (p,{s with ptr_eq_oracle := some po}) = (r,{s' with ptr_eq_oracle := some rest}) ∧
          (r ≠ some .Error → rest = drop_trace (ptr_eq_trace p s) po) := by
  rintro ⟨h, h1, h2⟩ po ht
  have := Aux.M12PartC.T_or Aux.M12PartC.trace_ok p s h1 h2 po ht
  rw [h] at this
  rw [Aux.M12PartC.drop_eq]
  exact this
/- HOL4: ptr_eq_trace_prefix tr tr -/
theorem ptr_eq_trace_prefix_refl {α : Type} (tr : List (List α)) : ptr_eq_trace_prefix tr tr :=
  Aux.M12PartC.tpf_refl tr
/- HOL4: ptr_eq_trace_prefix [] tr -/
theorem ptr_eq_trace_prefix_NIL {α : Type} (tr : List (List α)) : ptr_eq_trace_prefix [] tr := by
  simp [ptr_eq_trace_prefix]
/- HOL4: ptr_eq_trace_prefix [a] tr ⇔ tr ≠ [] ∧ a ≼ HD tr -/
theorem ptr_eq_trace_prefix_SING {α : Type} [Nonempty α] (a : List α) (tr : List (List α)) :
  ptr_eq_trace_prefix [a] tr ↔ tr ≠ [] ∧ HOL.isPREFIX a (HOL.HD tr) := by
  cases tr <;> simp [ptr_eq_trace_prefix, HOL.LAST, HOL.EL, HOL.HD]
/- HOL4: ptr_eq_trace_prefix [[]] tr ⇔ tr ≠ [] -/
theorem ptr_eq_trace_prefix_NIL_epoch {α : Type} (tr : List (List α)) :
  ptr_eq_trace_prefix [[]] tr ↔ tr ≠ [] := by
  cases tr <;> simp [ptr_eq_trace_prefix, HOL.LAST, HOL.EL, HOL.isPREFIX]
/- HOL4: ∀a t1 tr. t1 ≠ [] ⇒ (ptr_eq_trace_prefix (a::t1) tr ⇔ tr ≠ [] ∧ a = HD tr ∧ ptr_eq_trace_prefix t1 (TL tr)) -/
theorem ptr_eq_trace_prefix_CONS {α : Type} (a : List α) (t1 tr : List (List α)) :
  t1 ≠ [] → (ptr_eq_trace_prefix (a :: t1) tr ↔
    tr ≠ [] ∧ a = HOL.HD tr ∧ ptr_eq_trace_prefix t1 (HOL.TL tr)) := by
  intro hne
  obtain ⟨d, ds, rfl⟩ := Aux.M12PartC.ne_cons hne
  cases tr with
  | nil => simp [ptr_eq_trace_prefix]
  | cons c cs =>
    constructor
    · rintro ⟨h1, h2, h3⟩
      simp only [List.length_cons] at h1 h2
      refine ⟨by simp, (h2 0 (by omega)).symm, ?_, ?_, fun _ => h3 (by simp)⟩
      · simp only [List.length_cons, HOL.TL]; omega
      · intro e he
        simp only [List.length_cons] at he
        exact h2 (e+1) (by omega)
    · rintro ⟨_, h, h1, h2, h3⟩
      have h : a = c := h
      subst h
      simp only [List.length_cons, HOL.TL] at h1 h2
      refine ⟨by simp only [List.length_cons]; omega, ?_, fun _ => h3 (by simp)⟩
      intro e he
      simp only [List.length_cons] at he
      cases e with
      | zero => rfl
      | succ e => exact h2 e (by omega)
/- HOL4: ptr_eq_trace_prefix tr1 tr2 ∧ ptr_eq_trace_prefix tr2 tr3 ⇒ ptr_eq_trace_prefix tr1 tr3 -/
theorem ptr_eq_trace_prefix_trans {α : Type} (tr1 tr2 tr3 : List (List α)) :
  ptr_eq_trace_prefix tr1 tr2 ∧ ptr_eq_trace_prefix tr2 tr3 → ptr_eq_trace_prefix tr1 tr3 :=
  fun h => Aux.M12PartC.tpf_trans h.1 h.2
/- HOL4: ∀t1 t2. t1 ≠ [] ∧ t2 ≠ [] ⇒ ptr_eq_trace_prefix t1 (epoch_append t1 t2) -/
theorem ptr_eq_trace_prefix_epoch_append {α : Type} (t1 t2 : List (List α)) :
  t1 ≠ [] ∧ t2 ≠ [] → ptr_eq_trace_prefix t1 (epoch_append t1 t2) :=
  fun h => Aux.M12PartC.tpf_ea h.1 h.2
/- HOL4: ∀t1 t2 t3. t1 ≠ [] ∧ t2 ≠ [] ∧ t3 ≠ [] ∧ ptr_eq_trace_prefix t1 t2 ⇒ ptr_eq_trace_prefix t1 (epoch_append t2 t3) -/
theorem ptr_eq_trace_prefix_epoch_append1 {α : Type} (t1 t2 t3 : List (List α)) :
  t1 ≠ [] ∧ t2 ≠ [] ∧ t3 ≠ [] ∧ ptr_eq_trace_prefix t1 t2 → ptr_eq_trace_prefix t1 (epoch_append t2 t3) :=
  fun h => Aux.M12PartC.tpf_trans h.2.2.2 (Aux.M12PartC.tpf_ea h.2.1 h.2.2.1)
/- HOL4: ∀t1 t2 t2'. t1 ≠ [] ∧ t2 ≠ [] ∧ t2' ≠ [] ∧ ptr_eq_trace_prefix t2 t2' ⇒ ptr_eq_trace_prefix (epoch_append t1 t2) (epoch_append t1 t2') -/
theorem ptr_eq_trace_prefix_epoch_append_cong {α : Type} (t1 t2 t2' : List (List α)) :
  t1 ≠ [] ∧ t2 ≠ [] ∧ t2' ≠ [] ∧ ptr_eq_trace_prefix t2 t2' → ptr_eq_trace_prefix (epoch_append t1 t2) (epoch_append t1 t2') :=
  fun h => Aux.M12PartC.tpf_cong h.1 h.2.1 h.2.2.2
/- HOL4: dec_clock (inc_clock n t) = t with clock := t.clock + n − 1 -/
theorem dec_clock_add_clock {α C F : Type} [Nonempty C] [Nonempty F] (s : state α C F) (extra : Nat) :
    s.clock ≠ 0 → dec_clock {s with clock := extra + s.clock} = {dec_clock s with clock := extra + (dec_clock s).clock} := by
  intro h
  have : extra + s.clock - 1 = extra + (s.clock - 1) := by omega
  simp only [dec_clock, this]
/- HOL4: (dec_clock s).locals = s.locals /\ (dec_clock s).locals_size = s.locals_size /\ (dec_clock s).ptr_eq_oracle = s.ptr_eq_oracle /\ (dec_clock s).ptr_eq_rel = s.ptr_eq_rel /\ (dec_clock s).fp_regs = s.fp_regs /\ (dec_clock s).store = s.store /\ (dec_clock s).stack = s.stack /\ (dec_clock s).stack_limit = s.stack_limit /\ (dec_clock s).stack_max = s.stack_max /\ (dec_clock s).stack_size = s.stack_size /\ (dec_clock s).memory = s.memory /\ (dec_clock s).mdomain = s.mdomain /\ (dec_clock s).sh_mdomain = s.sh_mdomain /\ (dec_clock s).permute = s.permute /\ (dec_clock s).compile = s.compile /\ (dec_clock s).compile_oracle = s.compile_oracle /\ (dec_clock s).code_buffer = s.code_buffer /\ (dec_clock s).data_buffer = s.data_buffer /\ (dec_clock s).gc_fun = s.gc_fun /\ (dec_clock s).handler = s.handler /\ (dec_clock s).termdep = s.termdep /\ (dec_clock s).code = s.code /\ ((dec_clock s).be <=> s.be) /\ (dec_clock s).ffi = s.ffi /\ (dec_clock (s with locals := locs)).clock = (dec_clock s).clock /\ (dec_clock (s with permute := p)).clock = (dec_clock s).clock /\ dec_clock (s with ptr_eq_oracle := po) = dec_clock s with ptr_eq_oracle := po /\ dec_clock (s with ptr_eq_rel := prel) = dec_clock s with ptr_eq_rel := prel -/
theorem dec_clock_const {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (locs : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  (dec_clock s).locals = s.locals ∧ (dec_clock s).locals_size = s.locals_size ∧
  (dec_clock s).ptr_eq_oracle = s.ptr_eq_oracle ∧ (dec_clock s).ptr_eq_rel = s.ptr_eq_rel ∧
  (dec_clock s).fp_regs = s.fp_regs ∧ (dec_clock s).store = s.store ∧
  (dec_clock s).stack = s.stack ∧ (dec_clock s).stack_limit = s.stack_limit ∧
  (dec_clock s).stack_max = s.stack_max ∧ (dec_clock s).stack_size = s.stack_size ∧
  (dec_clock s).memory = s.memory ∧ (dec_clock s).mdomain = s.mdomain ∧
  (dec_clock s).sh_mdomain = s.sh_mdomain ∧ (dec_clock s).permute = s.permute ∧
  (dec_clock s).compile = s.compile ∧ (dec_clock s).compile_oracle = s.compile_oracle ∧
  (dec_clock s).code_buffer = s.code_buffer ∧ (dec_clock s).data_buffer = s.data_buffer ∧
  (dec_clock s).gc_fun = s.gc_fun ∧ (dec_clock s).handler = s.handler ∧
  (dec_clock s).termdep = s.termdep ∧ (dec_clock s).code = s.code ∧
  ((dec_clock s).be ↔ s.be) ∧ (dec_clock s).ffi = s.ffi ∧
  (dec_clock {s with locals := locs}).clock = (dec_clock s).clock ∧
  (dec_clock {s with permute := p}).clock = (dec_clock s).clock ∧
  dec_clock {s with ptr_eq_oracle := po} = {dec_clock s with ptr_eq_oracle := po} ∧
  dec_clock {s with ptr_eq_rel := prel} = {dec_clock s with ptr_eq_rel := prel} := by
  simp only [dec_clock, and_self, iff_self]
/- HOL4: ∀p s r s' extra. evaluate (p,s) = (r,s') ⇒ ptr_eq_trace_prefix (ptr_eq_trace p s) (ptr_eq_trace p (s with clock := s.clock + extra)) ∧ (r ≠ SOME TimeOut ⇒ ptr_eq_trace p (s with clock := s.clock + extra) = ptr_eq_trace p s) -/
theorem ptr_eq_trace_mono {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s s' : state α C F) (r : Option (result α)) (extra : Nat) :
    evaluate (p,s) = (r,s') → ptr_eq_trace_prefix (ptr_eq_trace p s) (ptr_eq_trace p ({s with clock := s.clock + extra})) ∧
      (r ≠ some .TimeOut → ptr_eq_trace p ({s with clock := s.clock + extra}) = ptr_eq_trace p s) := by
  intro h
  have := Aux.M12PartC.T_clk Aux.M12PartC.trace_ok p s extra
  rw [h] at this
  exact this
/- HOL4: ∀t1 t2 n. t1 ≠ [] ∧ t2 ≠ [] ∧ LENGTH t1 ≤ n + 1 ⇒ TAKE (n + 1) (epoch_append t1 t2) = epoch_append t1 (TAKE (n + 2 − LENGTH t1) t2) -/
theorem TAKE_epoch_append_short {α : Type} (t1 t2 : List (List α)) (n : Nat) :
    t1 ≠ [] ∧ t2 ≠ [] ∧ t1.length ≤ n + 1 → (epoch_append t1 t2).take (n + 1) = epoch_append t1 (t2.take (n + 2 - t1.length)) :=
  fun h => Aux.M12PartC.ea_short h.1 h.2.1 h.2.2
/- HOL4: ∀t1 t2 n. t1 ≠ [] ∧ n + 2 ≤ LENGTH t1 ⇒ TAKE (n + 1) (epoch_append t1 t2) = TAKE (n + 1) t1 -/
theorem TAKE_epoch_append_long {α : Type} (t1 t2 : List (List α)) (n : Nat) :
    t1 ≠ [] ∧ n + 2 ≤ t1.length → (epoch_append t1 t2).take (n + 1) = t1.take (n + 1) :=
  fun h => Aux.M12PartC.ea_long h.1 h.2
/- HOL4: cut_state (names,LN) s = NONE ⇒ ptr_eq_trace (Loop names c exit_names) s = [[]] -/
theorem ptr_eq_trace_Loop_NONE {α C F : Type} [Nonempty C] [Nonempty F]
    (names exit_names : HOL.num_set) (c : wordLang.prog) (s : state α C F) :
    cut_state (names,HOL.LN) s = none → ptr_eq_trace (.Loop names c exit_names) s = [[]] := by
  intro h
  rw [Aux.M12PartC.trace_ok.loop]
  unfold cut_state at h
  cases hc : cut_env (names,HOL.LN) s.locals with
  | none => rfl
  | some e => rw [hc] at h; cases h
/- HOL4: get_vars args s = NONE ⇒ ptr_eq_trace (Call ret dest args handler) s = [[]] -/
theorem ptr_eq_trace_Call_NONE {α C F : Type} [Nonempty C] [Nonempty F]
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (dest : Option Nat)
    (args : List Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    get_vars args s = none → ptr_eq_trace (.Call ret dest args handler) s = [[]] := by
  intro h
  rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
  · rw [Aux.M12PartC.trace_ok.calln, h]
  · rw [Aux.M12PartC.trace_ok.calls, h]
/- HOL4: get_vars args s = SOME xs ∧ bad_dest_args dest args ⇒ ptr_eq_trace (Call ret dest args handler) s = [[]] -/
theorem ptr_eq_trace_Call_bad {α C F : Type} [Nonempty C] [Nonempty F]
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (dest : Option Nat)
    (args : List Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F)
    (xs : List (word_loc α)) :
    get_vars args s = some xs ∧ bad_dest_args dest args → ptr_eq_trace (.Call ret dest args handler) s = [[]] := by
  rintro ⟨h, hb⟩
  rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
  · rw [Aux.M12PartC.trace_ok.calln, h]; exact if_pos hb
  · rw [Aux.M12PartC.trace_ok.calls, h]; exact if_pos hb
/- HOL4: get_vars args s = SOME xs ∧ ¬bad_dest_args dest args ∧ find_code dest (add_ret_loc ret xs) s.code s.stack_size = NONE ⇒ ptr_eq_trace (Call ret dest args handler) s = [[]] -/
theorem ptr_eq_trace_Call_nocode {α C F : Type} [Nonempty C] [Nonempty F]
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (dest : Option Nat)
    (args : List Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F)
    (xs : List (word_loc α)) :
    get_vars args s = some xs ∧ ¬bad_dest_args dest args ∧ find_code dest (add_ret_loc ret xs) s.code s.stack_size = none →
      ptr_eq_trace (.Call ret dest args handler) s = [[]] := by
  rintro ⟨h, hb, hf⟩
  rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
  · have hf : find_code dest xs s.code s.stack_size = none := hf
    rw [Aux.M12PartC.trace_ok.calln, h]
    dsimp only
    rw [if_neg hb, hf]
  · have hf : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size = none := hf
    rw [Aux.M12PartC.trace_ok.calls, h]
    dsimp only
    rw [if_neg hb, hf]
/- HOL4: get_vars args s = SOME xs ∧ ¬bad_dest_args dest args ∧ find_code dest (add_ret_loc ret xs) s.code s.stack_size = SOME (args1,prog1,ss) ∧ ret = NONE ⇒ ptr_eq_trace (Call ret dest args handler) s = if handler = NONE ∧ s.clock ≠ 0 then ptr_eq_trace prog1 (call_env args1 ss (dec_clock s)) else [[]] -/
theorem ptr_eq_trace_Call_tail {α C F : Type} [Nonempty C] [Nonempty F]
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (dest : Option Nat)
    (args : List Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F)
    (xs : List (word_loc α)) (args1 : List (word_loc α)) (prog1 : wordLang.prog) (ss : Option Nat) :
    get_vars args s = some xs ∧ ¬bad_dest_args dest args ∧ find_code dest (add_ret_loc ret xs) s.code s.stack_size = some (args1,prog1,ss) ∧ ret = none →
      ptr_eq_trace (.Call ret dest args handler) s = if handler = none ∧ s.clock ≠ 0 then ptr_eq_trace prog1 (call_env args1 ss (dec_clock s)) else [[]] := by
  rintro ⟨h, hb, hf, rfl⟩
  have hf : find_code dest xs s.code s.stack_size = some (args1,prog1,ss) := hf
  rw [Aux.M12PartC.trace_ok.calln, h]
  dsimp only
  rw [if_neg hb, hf]
/- HOL4: get_vars args s = SOME xs ∧ ¬bad_dest_args dest args ∧ find_code dest (add_ret_loc (SOME (rn,(n1,n2),ret_handler,l1,l2)) xs) s.code s.stack_size = SOME (args1,prog1,ss) ∧ domain n1 ≠ ∅ ∧ ALL_DISTINCT rn ∧ cut_envs (n1,n2) s.locals = SOME envs ∧ s.clock ≠ 0 ∧ evaluate (prog1,call_env args1 ss (push_env envs handler (dec_clock s))) = (bres,bst) ⇒ ptr_eq_trace (Call (SOME (rn,(n1,n2),ret_handler,l1,l2)) dest args handler) s = (let b1 = ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s))) in case bres of SOME (Result w l) => if w ≠ Loc l1 l2 ∨ LENGTH l ≠ LENGTH rn then b1 else case pop_env bst of NONE => b1 | SOME s1 => if domain s1.locals = domain (FST envs) ∪ domain (SND envs) then epoch_append b1 (ptr_eq_trace ret_handler (set_vars rn l s1)) else b1 | SOME (Exception w w0) => case handler of NONE => b1 | SOME (hn,h,hl1,hl2) => if w ≠ Loc hl1 hl2 ∨ domain bst.locals ≠ domain (FST envs) ∪ domain (SND envs) then b1 else epoch_append b1 (ptr_eq_trace h (set_var hn w0 bst)) | _ => b1) -/
theorem ptr_eq_trace_Call_ret {α C F : Type} [Nonempty C] [Nonempty F]
    (args : List Nat) (s : state α C F) (xs : List (word_loc α)) (dest : Option Nat)
    (rn : List Nat) (n1 n2 : HOL.num_set) (ret_handler : wordLang.prog) (l1 l2 : Nat)
    (args1 : List (word_loc α)) (prog1 : wordLang.prog) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat))
    (bres : Option (result α)) (bst : state α C F) :
  get_vars args s = some xs ∧ ¬bad_dest_args dest args ∧
  find_code dest (add_ret_loc (some (rn,(n1,n2),ret_handler,l1,l2)) xs) s.code s.stack_size = some (args1,prog1,ss) ∧
  sptree.domain n1 ≠ HOL.EMPTY ∧ HOL.ALL_DISTINCT rn ∧ cut_envs (n1,n2) s.locals = some envs ∧ s.clock ≠ 0 ∧
  evaluate (prog1,call_env args1 ss (push_env envs handler (dec_clock s))) = (bres,bst) →
  ptr_eq_trace (.Call (some (rn,(n1,n2),ret_handler,l1,l2)) dest args handler) s =
    (let b1 := ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))
     match bres with
     | some (.Result w l) => if w ≠ .Loc l1 l2 ∨ l.length ≠ rn.length then b1 else
         match pop_env bst with
         | none => b1
         | some s1 => if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then epoch_append b1 (ptr_eq_trace ret_handler (set_vars rn l s1)) else b1
     | some (.Exception w w0) => match handler with
         | none => b1
         | some (hn,h,hl1,hl2) => if w ≠ .Loc hl1 hl2 ∨ sptree.domain bst.locals ≠ HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then b1 else epoch_append b1 (ptr_eq_trace h (set_var hn w0 bst))
     | _ => b1) := by
  rintro ⟨h, hb, hf, h1, h2, h3, h4, h5⟩
  have hf : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size = some (args1,prog1,ss) := hf
  have hd : ¬ (sptree.domain n1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT rn) :=
    fun h => h.elim h1 (fun h => h h2)
  rw [Aux.M12PartC.trace_ok.calls, h]
  dsimp only
  rw [if_neg hb, hf]
  dsimp only
  rw [if_neg hd, h3]
  dsimp only
  rw [if_neg h4, show Aux.M12PartC.callSt args1 ss envs handler s =
    call_env args1 ss (push_env envs handler (dec_clock s)) from rfl, h5]
  generalize ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s))) = b1
  rcases bres with _ | r
  · rfl
  cases r with
  | Exception v w => rcases handler with _ | ⟨n', q, l1', l2'⟩ <;> rfl
  | _ => rfl
/- HOL4: get_vars args s = SOME xs ∧ ¬bad_dest_args dest args ∧ find_code dest (add_ret_loc (SOME (rn,(n1,n2),ret_handler,l1,l2)) xs) s.code s.stack_size = SOME (args1,prog1,ss) ∧ domain n1 ≠ ∅ ∧ ALL_DISTINCT rn ∧ cut_envs (n1,n2) s.locals = SOME envs ∧ s.clock ≠ 0 ∧ evaluate (prog1,call_env args1 ss (push_env envs handler (dec_clock s))) = (bres,bst) ⇒ LENGTH (ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))) ≤ LENGTH (ptr_eq_trace (Call (SOME (rn,(n1,n2),ret_handler,l1,l2)) dest args handler) s) ∧ ∀m. ¬(LENGTH (ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))) ≤ m + 1 ∧ bres ≠ SOME Error) ⇒ TAKE (m + 1) (ptr_eq_trace (Call (SOME (rn,(n1,n2),ret_handler,l1,l2)) dest args handler) s) = TAKE (m + 1) (ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))) -/
theorem ptr_eq_trace_Call_ret_bound {α C F : Type} [Nonempty C] [Nonempty F]
    (args : List Nat) (s : state α C F) (xs : List (word_loc α)) (dest : Option Nat)
    (rn : List Nat) (n1 n2 : HOL.num_set) (ret_handler : wordLang.prog) (l1 l2 : Nat)
    (args1 : List (word_loc α)) (prog1 : wordLang.prog) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat))
    (bres : Option (result α)) (bst : state α C F) :
  get_vars args s = some xs ∧ ¬bad_dest_args dest args ∧
  find_code dest (add_ret_loc (some (rn,(n1,n2),ret_handler,l1,l2)) xs) s.code s.stack_size = some (args1,prog1,ss) ∧
  sptree.domain n1 ≠ HOL.EMPTY ∧ HOL.ALL_DISTINCT rn ∧ cut_envs (n1,n2) s.locals = some envs ∧ s.clock ≠ 0 ∧
  evaluate (prog1,call_env args1 ss (push_env envs handler (dec_clock s))) = (bres,bst) →
  (let body := ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))
   let call := ptr_eq_trace (.Call (some (rn,(n1,n2),ret_handler,l1,l2)) dest args handler) s
   body.length ≤ call.length ∧
   ∀m, ¬(body.length ≤ m + 1 ∧ bres ≠ some .Error) → call.take (m + 1) = body.take (m + 1)) := by
  rintro ⟨h, hb, hf, h1, h2, h3, h4, h5⟩
  have hf : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size = some (args1,prog1,ss) := hf
  have hd : ¬ (sptree.domain n1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT rn) :=
    fun h => h.elim h1 (fun h => h h2)
  have hcall : ptr_eq_trace (.Call (some (rn,(n1,n2),ret_handler,l1,l2)) dest args handler) s =
      Aux.M12PartC.trRet ptr_eq_trace rn envs ret_handler l1 l2 handler (bres,bst)
        (ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))) := by
    rw [Aux.M12PartC.trace_ok.calls, h]
    dsimp only
    rw [if_neg hb, hf]
    dsimp only
    rw [if_neg hd, h3]
    dsimp only
    rw [if_neg h4, show Aux.M12PartC.callSt args1 ss envs handler s =
      call_env args1 ss (push_env envs handler (dec_clock s)) from rfl, h5]
  dsimp only
  rw [hcall]
  have hne := ptr_eq_trace_not_nil prog1 (call_env args1 ss (push_env envs handler (dec_clock s)))
  revert hne
  generalize ptr_eq_trace prog1 (call_env args1 ss (push_env envs handler (dec_clock s))) = b1
  intro hne
  obtain ⟨e1, e2⟩ := Aux.M12PartC.ext_ret (Aux.M12PartC.trace_ok (α := α) (C := C) (F := F)) rn envs
    ret_handler l1 l2 handler (bres,bst) b1
  constructor
  · rcases e2 with e2 | ⟨c, hc, e2⟩
    · rw [e2]; exact Nat.le_refl _
    · have : c.length ≠ 0 := fun h => hc (List.eq_nil_of_length_eq_zero h)
      rw [e2, Aux.M12PartC.ea_len hne hc]; omega
  · intro m hm
    by_cases hE : bres = some .Error
    · rw [(e1 (Or.inl hE)).2]
    · rcases e2 with e2 | ⟨c, hc, e2⟩
      · rw [e2]
      · rw [e2]
        refine Aux.M12PartC.ea_long hne ?_
        have : ¬ b1.length ≤ m + 1 := fun h => hm ⟨h, hE⟩
        omega
/- HOL4: cut_state (names,LN) s = SOME s0 ∧ evaluate (c,s0) = (res,s1) ⇒ ptr_eq_trace (Loop names c exit_names) s = if cont_loop res ∧ s1.clock ≠ 0 then epoch_append (ptr_eq_trace c s0) (ptr_eq_trace (STOP (Loop names c exit_names)) (dec_clock s1)) else ptr_eq_trace c s0 -/
theorem ptr_eq_trace_Loop_SOME {α C F : Type} [Nonempty C] [Nonempty F]
    (names exit_names : HOL.num_set) (c : wordLang.prog) (s s0 s1 : state α C F) (res : Option (result α)) :
    cut_state (names,HOL.LN) s = some s0 ∧ evaluate (c,s0) = (res,s1) →
      ptr_eq_trace (.Loop names c exit_names) s = if cont_loop res ∧ s1.clock ≠ 0 then
        epoch_append (ptr_eq_trace c s0) (ptr_eq_trace (.Loop names c exit_names) (dec_clock s1)) else ptr_eq_trace c s0 := by
  rintro ⟨h, he⟩
  unfold cut_state at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨env, hc, rfl⟩ := h
  rw [Aux.M12PartC.trace_ok.loop, hc]
  dsimp only
  rw [he]
  rfl
/- HOL4: ∀p s r s' co' n r2 s2. evaluate (p,s) = (r,s') ∧ evaluate (p,s with compile_oracle := co') = (r2,s2) ∧ s.ptr_eq_oracle = NONE ∧ (∀j. j < n ⇒ s.compile_oracle j = co' j) ∧ FST (s.compile_oracle n) = FST (co' n) ⇒ TAKE (n+1) (ptr_eq_trace p s) = TAKE (n+1) (ptr_eq_trace p (s with compile_oracle := co')) ∧ ((LENGTH (ptr_eq_trace p s) ≤ n + 1 ∧ r ≠ SOME Error) ∨ (LENGTH (ptr_eq_trace p (s with compile_oracle := co')) ≤ n + 1 ∧ r2 ≠ SOME Error) ⇒ r2 = r ∧ s2 = s' with compile_oracle := shift_seq (LENGTH (ptr_eq_trace p s) − 1) co' ∧ ptr_eq_trace p (s with compile_oracle := co') = ptr_eq_trace p s) -/
theorem evaluate_compile_oracle_prefix {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s s' s2 : state α C F) (r r2 : Option (result α))
    (co' : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) (n : Nat) :
    evaluate (p,s) = (r,s') ∧ evaluate (p,{s with compile_oracle := co'}) = (r2,s2) ∧ s.ptr_eq_oracle = none ∧
      (∀ j, j < n → s.compile_oracle j = co' j) ∧ (s.compile_oracle n).1 = (co' n).1 →
      (ptr_eq_trace p s).take (n + 1) = (ptr_eq_trace p {s with compile_oracle := co'}).take (n + 1) ∧
      ((ptr_eq_trace p s).length ≤ n + 1 ∧ r ≠ some .Error ∨
       (ptr_eq_trace p {s with compile_oracle := co'}).length ≤ n + 1 ∧ r2 ≠ some .Error →
        r2 = r ∧ s2 = {s' with compile_oracle := misc.shift_seq ((ptr_eq_trace p s).length - 1) co'} ∧
          ptr_eq_trace p {s with compile_oracle := co'} = ptr_eq_trace p s) := by
  rintro ⟨h, h', h1, h2, h3⟩
  obtain ⟨k1, k2⟩ := Aux.M12PartC.T_co Aux.M12PartC.trace_ok p s ⟨n, s.compile_oracle, co', h2, h3⟩ rfl h1
  rw [h] at k2
  dsimp only at k1 k2
  rw [h'] at k2
  refine ⟨k1, fun hd => ?_⟩
  obtain ⟨_, k3, k4, _⟩ := k2 hd
  exact ⟨congrArg Prod.fst k4, congrArg Prod.snd k4, k3⟩
/- HOL4: ∀bs. (∀k k'. k ≤ k' ⇒ bs k ≼ bs k') ⇒ ∃po. ∀k i. i < LENGTH (bs k) ⇒ ((bs k)❲i❳ ⇔ po i) -/
theorem oracle_of_limit_exists (bs : Nat → List Prop) :
    (∀ k k', k ≤ k' → HOL.isPREFIX (bs k) (bs k')) → ∃ po : Nat → Prop, ∀ k i, i < (bs k).length → ((bs k)[i]! ↔ po i) := by
  intro h
  obtain ⟨po, hpo⟩ := Aux.M12PartC.limit_exists bs (fun k k' hk => (Aux.isPREFIX_iff _ _).1 (h k k' hk))
  refine ⟨po, fun k i hi => ?_⟩
  rw [getElem!_pos (bs k) i hi]
  exact iff_of_eq (hpo k i _ (List.getElem?_eq_getElem hi))
/- HOL4: ∀t1 t2 i. ptr_eq_trace_prefix t1 t2 ∧ i < LENGTH t1 ⇒ i < LENGTH t2 ∧ t1❲i❳ ≼ t2❲i❳ -/
theorem ptr_eq_trace_prefix_EL {α : Type} (t1 t2 : List (List α)) (i : Nat) :
    ptr_eq_trace_prefix t1 t2 ∧ i < t1.length → i < t2.length ∧ HOL.isPREFIX (HOL.EL i t1) (HOL.EL i t2) := by
  rintro ⟨h, hi⟩
  obtain ⟨l', h1, h2⟩ := Aux.M12PartC.tpf_get h (List.getElem?_eq_getElem hi)
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
  refine ⟨h3, ?_⟩
  rw [Aux.EL_eq _ _ hi, Aux.EL_eq _ _ h3, h4]
  exact (Aux.isPREFIX_iff _ _).2 h2
/- HOL4: ∀t start i k. epoch_prefix (ptr_eq_trace (Call NONE (SOME start) [0] NONE) (t with clock := k)) i (epoch_limit t start i) -/
theorem epoch_limit_spec {α C F : Type} [Nonempty C] [Nonempty F]
    (t : state α C F) (start i k : Nat) :
    epoch_prefix (ptr_eq_trace (.Call none (some start) [0] none) {t with clock := k}) i (epoch_limit t start i) :=
  Classical.epsilon_spec (Aux.M12PartC.epoch_lim t (.Call none (some start) [0] none) i) k
/- HOL4: ∀t start i. ∃a. ∀k. epoch_prefix (ptr_eq_trace (Call NONE (SOME start) [0] NONE) (t with clock := k)) i a -/
theorem epoch_limit_exists {α C F : Type} [Nonempty C] [Nonempty F] (t : state α C F) (start i : Nat) :
    ∃ a : Nat → Prop, ∀ k, epoch_prefix (ptr_eq_trace (.Call none (some start) [0] none) {t with clock := k}) i a :=
  Aux.M12PartC.epoch_lim t (.Call none (some start) [0] none) i
/- HOL4: ∀i Syn wst start. LENGTH (ptr_eq_epochs Syn wst start i) = i -/
theorem ptr_eq_epochs_LENGTH {D α C F : Type} (i : Nat) (Syn : (Nat → Nat → Prop) → D)
    (wst : D → state α C F) (start : Nat) : (ptr_eq_epochs Syn wst start i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ptr_eq_epochs, List.length_append, ih, List.length_cons, List.length_nil]
/- HOL4: ptr_eq_epochs Syn wst start i ≼ ptr_eq_epochs Syn wst start (SUC i) -/
theorem ptr_eq_epochs_SUC_prefix {D α C F : Type} (i : Nat) (Syn : (Nat → Nat → Prop) → D)
    (wst : D → state α C F) (start : Nat) : HOL.isPREFIX (ptr_eq_epochs Syn wst start i) (ptr_eq_epochs Syn wst start (i + 1)) :=
  (Aux.isPREFIX_iff _ _).2 (List.prefix_append _ _)
/- HOL4: ∀j i Syn wst start. i ≤ j ⇒ ptr_eq_epochs Syn wst start i ≼ ptr_eq_epochs Syn wst start j -/
theorem ptr_eq_epochs_prefix {D α C F : Type} (j i : Nat) (Syn : (Nat → Nat → Prop) → D)
    (wst : D → state α C F) (start : Nat) : i ≤ j → HOL.isPREFIX (ptr_eq_epochs Syn wst start i) (ptr_eq_epochs Syn wst start j) := by
  intro h
  rw [Aux.isPREFIX_iff]
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact List.IsPrefix.trans ih (List.prefix_append _ _)
/- HOL4: ∀i j Syn wst start. j < i ⇒ ptr_eq_pad (ptr_eq_epochs Syn wst start i) j = ptr_eq_fix Syn wst start j -/
theorem ptr_eq_pad_prefix {D α C F : Type} (i j : Nat) (Syn : (Nat → Nat → Prop) → D)
    (wst : D → state α C F) (start : Nat) : j < i → ptr_eq_pad (ptr_eq_epochs Syn wst start i) j = ptr_eq_fix Syn wst start j := by
  intro h
  have h1 : j < (ptr_eq_epochs Syn wst start i).length := by rw [ptr_eq_epochs_LENGTH]; exact h
  have h2 : j < (ptr_eq_epochs Syn wst start (j+1)).length := by rw [ptr_eq_epochs_LENGTH]; omega
  have h3 := (Aux.isPREFIX_iff _ _).1 (ptr_eq_epochs_prefix i (j+1) Syn wst start h)
  unfold ptr_eq_pad ptr_eq_fix
  rw [if_pos h1, Aux.EL_eq _ _ h1, Aux.EL_eq _ _ h2]
  have h4 := Aux.M12PartC.prefix_get h3 (List.getElem?_eq_getElem h2)
  rw [List.getElem?_eq_getElem h1] at h4
  exact Option.some.inj h4
/- HOL4: (∀po po' i. (∀j. j ≤ i ⇒ po j = po' j) ⇒ Syn po i = Syn po' i) ∧ (∀syn. wst syn = t0 with compile_oracle := mkco syn) ∧ t0.ptr_eq_oracle = NONE ∧ (∀m dm st w. t0.ptr_eq_rel m dm st w w) ∧ (∀syn syn' i. (∀j. j ≤ i ⇒ syn j = syn' j) ⇒ mkco syn i = mkco syn' i) ∧ (∀syn syn' i. (∀j. j < i ⇒ syn j = syn' j) ⇒ FST (mkco syn i) = FST (mkco syn' i)) ⇒ ∀k. ∃rest. evaluate (Call NONE (SOME start) [0] NONE, wst (Syn (ptr_eq_fix Syn wst start)) with <|clock := k; ptr_eq_oracle := SOME (ptr_eq_fix Syn wst start)|>) = (I ## (λt. t with ptr_eq_oracle := SOME rest)) (evaluate (Call NONE (SOME start) [0] NONE, wst (Syn (ptr_eq_fix Syn wst start)) with clock := k)) -/
theorem ptr_eq_fix_thm {α C F D : Type} [Nonempty C] [Nonempty F]
    (Syn : (Nat → Nat → Prop) → Nat → D) (wst : (Nat → D) → state α C F) (start : Nat)
    (t0 : state α C F)
    (mkco : (Nat → D) → Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) :
  ((∀ (po po' : Nat → Nat → Prop) i, (∀ j, j ≤ i → po j = po' j) → Syn po i = Syn po' i) ∧
   (∀ syn, wst syn = {t0 with compile_oracle := mkco syn}) ∧
   t0.ptr_eq_oracle = none ∧ (∀ m dm st w, t0.ptr_eq_rel m dm st w w) ∧
   (∀ syn syn' i, (∀ j, j ≤ i → syn j = syn' j) → mkco syn i = mkco syn' i) ∧
   (∀ syn syn' i, (∀ j, j < i → syn j = syn' j) → (mkco syn i).1 = (mkco syn' i).1)) →
  ∀ k, ∃ rest, evaluate (.Call none (some start) [0] none,
      {wst (Syn (ptr_eq_fix Syn wst start)) with clock := k, ptr_eq_oracle := some (ptr_eq_fix Syn wst start)}) =
    ((evaluate (.Call none (some start) [0] none,
      {wst (Syn (ptr_eq_fix Syn wst start)) with clock := k})).1,
      {(evaluate (.Call none (some start) [0] none,
      {wst (Syn (ptr_eq_fix Syn wst start)) with clock := k})).2 with ptr_eq_oracle := some rest}) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩ k
  have hfix : ∀ e, ptr_eq_fix Syn wst start e =
      epoch_limit (wst (Syn (ptr_eq_pad (ptr_eq_epochs Syn wst start e)))) start e := by
    intro e
    have h : e < (ptr_eq_epochs Syn wst start (e+1)).length := by rw [ptr_eq_epochs_LENGTH]; omega
    unfold ptr_eq_fix
    rw [Aux.EL_eq _ _ h]
    simp only [ptr_eq_epochs]
    rw [List.getElem_append_right (by rw [ptr_eq_epochs_LENGTH]; exact Nat.le_refl _)]
    simp
  have hsyn : ∀ e j, j < e → Syn (ptr_eq_fix Syn wst start) j =
      Syn (ptr_eq_pad (ptr_eq_epochs Syn wst start e)) j := by
    intro e j hj
    apply h1
    intro i hi
    exact (ptr_eq_pad_prefix e i Syn wst start (by omega)).symm
  have hag : trace_agrees (ptr_eq_trace (.Call none (some start) [0] none)
      {wst (Syn (ptr_eq_fix Syn wst start)) with clock := k}) (ptr_eq_fix Syn wst start) := by
    intro e
    rw [hfix e]
    have hspec := epoch_limit_spec (wst (Syn (ptr_eq_pad (ptr_eq_epochs Syn wst start e)))) start e k
    refine Aux.M12PartC.epf_take ?_ hspec
    rw [h2, h2]
    exact (Aux.M12PartC.T_co Aux.M12PartC.trace_ok (.Call none (some start) [0] none)
      {t0 with compile_oracle := mkco (Syn (ptr_eq_fix Syn wst start)), clock := k}
      ⟨e, mkco (Syn (ptr_eq_fix Syn wst start)), mkco (Syn (ptr_eq_pad (ptr_eq_epochs Syn wst start e))),
        fun j hj => h5 _ _ j (fun i hi => hsyn e i (by omega)), h6 _ _ e (fun i hi => hsyn e i hi)⟩ rfl h3).1
  obtain ⟨rest, h, _⟩ := Aux.M12PartC.T_or Aux.M12PartC.trace_ok (.Call none (some start) [0] none)
    {wst (Syn (ptr_eq_fix Syn wst start)) with clock := k} (by rw [h2]; exact h3) (by rw [h2]; exact h4)
    (ptr_eq_fix Syn wst start) hag
  exact ⟨rest, h⟩
/- HOL4: ∀tr1 tr2 e a. TAKE (e+1) tr1 = TAKE (e+1) tr2 ∧ epoch_prefix tr2 e a ⇒ epoch_prefix tr1 e a -/
theorem epoch_prefix_TAKE {α : Type} (tr1 tr2 : List (List α)) (e : Nat) (a : Nat → α) :
    tr1.take (e + 1) = tr2.take (e + 1) ∧ epoch_prefix tr2 e a → epoch_prefix tr1 e a :=
  fun h => Aux.M12PartC.epf_take h.1 h.2
/- HOL4: ∀s start po. (∀k. ∃rest. evaluate (Call NONE (SOME start) [0] NONE,s with <|clock := k; ptr_eq_oracle := SOME po|>) = (I ## (λt. t with ptr_eq_oracle := SOME rest)) (evaluate (Call NONE (SOME start) [0] NONE,s with clock := k))) ⇒ semantics (s with ptr_eq_oracle := SOME po) start = semantics s start -/
theorem semantics_ptr_eq_oracle {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (start : Nat) (po : Nat → Nat → Prop) :
    (∀ k, ∃ rest, evaluate (.Call none (some start) [0] none, {s with clock := k, ptr_eq_oracle := some po}) =
      (fun q : Option (result α) × state α C F => (q.1, {q.2 with ptr_eq_oracle := some rest}))
        (evaluate (.Call none (some start) [0] none, {s with clock := k}))) →
      semantics ({s with ptr_eq_oracle := some po}) start = semantics s start := by
  intro h
  have e1 : ∀ k, (evaluate (.Call none (some start) [0] none,
        ({({s with ptr_eq_oracle := some po} : state α C F) with clock := k} : state α C F))).1 =
      (evaluate (.Call none (some start) [0] none, {s with clock := k})).1 := by
    intro k
    obtain ⟨rest, h⟩ := h k
    have h' := congrArg Prod.fst h
    exact h'
  have e2 : ∀ k, (evaluate (.Call none (some start) [0] none,
        ({({s with ptr_eq_oracle := some po} : state α C F) with clock := k} : state α C F))).2.ffi =
      (evaluate (.Call none (some start) [0] none, {s with clock := k})).2.ffi := by
    intro k
    obtain ⟨rest, h⟩ := h k
    have h' := congrArg (fun q => q.2.ffi) h
    exact h'
  have gen : ∀ (E E' : Nat → Option (result α) × state α C F), (∀ k, (E k).1 = (E' k).1) →
      (∀ k, (E k).2.ffi = (E' k).2.ffi) → ∀ P : Option (result α) → ffi.outcome → Prop,
      (fun res => ∃ (k : Nat) (t : state α C F) (r : Option (result α)) (oc : ffi.outcome),
        E k = (r,t) ∧ P r oc ∧ res = ffi.Terminate oc t.ffi.io_events) =
      (fun res => ∃ (k : Nat) (t : state α C F) (r : Option (result α)) (oc : ffi.outcome),
        E' k = (r,t) ∧ P r oc ∧ res = ffi.Terminate oc t.ffi.io_events) := by
    intro E E' h1 h2 P
    funext res
    apply propext
    constructor
    · rintro ⟨k, t, r, oc, h3, h4, h5⟩
      refine ⟨k, (E' k).2, (E' k).1, oc, rfl, ?_, ?_⟩
      · rw [← h1 k, h3]; exact h4
      · rw [← h2 k, h3]; exact h5
    · rintro ⟨k, t, r, oc, h3, h4, h5⟩
      refine ⟨k, (E k).2, (E k).1, oc, rfl, ?_, ?_⟩
      · rw [h1 k, h3]; exact h4
      · rw [h2 k, h3]; exact h5
  unfold semantics
  dsimp only
  have g := gen _ _ e1 e2 (fun r oc => match r with
       | some (.FinalFFI e) => oc = ffi.FFI_outcome e
       | some (.Result _ _) => oc = ffi.Success
       | some .NotEnoughSpace => oc = ffi.Resource_limit_hit
       | _ => False)
  simp only [e1, e2]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact congrArg (fun S : HOL.set ffi.behaviour => match HOL.option_some S with
    | some res => res
    | none => ffi.Diverge (HOL.build_lprefix_lub
        (HOL.IMAGE (fun k => HOL.llist.fromList (evaluate (.Call none (some start) [0] none, { s with clock := k })).2.ffi.io_events) HOL.UNIV))) g
/- HOL4: ∀ls s y. get_vars ls s = SOME y ⇒ LENGTH y = LENGTH ls -/
theorem get_vars_length_lemma {α C F : Type} [Nonempty C] [Nonempty F] : ∀ (ls : List Nat) (s : state α C F) (y : List (word_loc α)), get_vars ls s = some y → y.length = ls.length := by
  intro ls
  induction ls with
  | nil => intro s y h; simp [get_vars] at h; subst y; rfl
  | cons v vs ih =>
    intro s y h
    simp only [get_vars] at h
    cases hv : get_var v s <;> cases ht : get_vars vs s <;> simp [hv, ht] at h
    cases h
    simp [ih s _ ht]
/- HOL4: stack_size (StackFrame n _0 _1 NONE::stack) = OPTION_MAP2 $+ n (stack_size stack) ∧ stack_size (StackFrame n _2 _3 (SOME handler)::stack) = OPTION_MAP2 $+ (OPTION_MAP ($+ 3) n) (stack_size stack) ∧ stack_size [] = SOME 1 -/
theorem stack_size_eq {α : Type} {β : Type} (n : Option Nat) (stack : List (stack_frame α)) (e0 e1 e2 e3 : List (Nat × word_loc α)) (handler : Nat × Nat × Nat) :
  stack_size (.StackFrame n e0 e1 none :: stack) = HOL.OPTION_MAP2 (α := Nat) (β := Nat) (γ := Nat) (fun a b => a + b) n (stack_size stack) ∧
  stack_size (.StackFrame n e2 e3 (some handler) :: stack) = HOL.OPTION_MAP2 (α := Nat) (β := Nat) (γ := Nat) (fun a b => a + b) (n.map (· + 3)) (stack_size stack) ∧
  stack_size ([] : List (stack_frame β)) = some 1 := by
  exact ⟨Aux.M12PartC.stack_cons (.StackFrame n e0 e1 none) stack, ⟨Aux.M12PartC.stack_cons (.StackFrame n e2 e3 (some handler)) stack, rfl⟩⟩
/- HOL4: stack_size (sfrm::stack) = OPTION_MAP2 $+ (stack_size_frame sfrm) (stack_size stack) ∧ stack_size [] = SOME 1 -/
theorem stack_size_eq2 {α : Type} {β : Type} (sfrm : stack_frame α) (stack : List (stack_frame α)) :
  stack_size (sfrm :: stack) = HOL.OPTION_MAP2 (α := Nat) (β := Nat) (γ := Nat) (fun a b => a + b) (stack_size_frame sfrm) (stack_size stack) ∧ stack_size ([] : List (stack_frame β)) = some 1 := by
  exact ⟨Aux.M12PartC.stack_cons sfrm stack, rfl⟩
/- HOL4: s_frame_val_eq (StackFrame n ls0 ls y) (StackFrame n' ls0' ls' y') ⇔ MAP SND ls = MAP SND ls' ∧ y = y' ∧ n = n' -/
theorem s_frame_val_eq_def2 {α : Type} (n n' : Option Nat) (ls0 ls0' ls ls' : List (Nat × word_loc α)) (y y' : Option (Nat × Nat × Nat)) :
  s_frame_val_eq (.StackFrame n ls0 ls y) (.StackFrame n' ls0' ls' y') ↔ ls.map Prod.snd = ls'.map Prod.snd ∧ y = y' ∧ n = n' := by
  simp [s_frame_val_eq, and_assoc, and_left_comm, and_comm]
/- HOL4: s_frame_key_eq (StackFrame n ls0 ls y) (StackFrame n' ls0' ls' y') ⇔ MAP FST ls = MAP FST ls' ∧ y = y' ∧ ls0 = ls0' ∧ n = n' -/
theorem s_frame_key_eq_def2 {α : Type} (n n' : Option Nat) (ls0 ls0' ls ls' : List (Nat × word_loc α)) (y y' : Option (Nat × Nat × Nat)) :
  s_frame_key_eq (.StackFrame n ls0 ls y) (.StackFrame n' ls0' ls' y') ↔ ls.map Prod.fst = ls'.map Prod.fst ∧ y = y' ∧ ls0 = ls0' ∧ n = n' := by
  simp [s_frame_key_eq, and_assoc, and_left_comm, and_comm]
/- HOL4: ∀l1 l2. s_key_eq l1 l2 ⇔ LIST_REL s_frame_key_eq l1 l2 -/
theorem s_key_eq_def2 {α : Type} (l1 l2 : List (stack_frame α)) : s_key_eq l1 l2 ↔ HOL.LIST_REL s_frame_key_eq l1 l2 := by
  induction l1 generalizing l2 <;> cases l2 <;> simp [s_key_eq, HOL.LIST_REL, *]
/- HOL4: ∀l1 l2. s_val_eq l1 l2 ⇔ LIST_REL s_frame_val_eq l1 l2 -/
theorem s_val_eq_def2 {α : Type} (l1 l2 : List (stack_frame α)) : s_val_eq l1 l2 ↔ HOL.LIST_REL s_frame_val_eq l1 l2 := by
  induction l1 generalizing l2 <;> cases l2 <;> simp [s_val_eq, HOL.LIST_REL, *]
/- HOL4: ∀ls. s_frame_key_eq ls ls ⇔ T -/
theorem s_frame_key_eq_refl {α : Type} (ls : stack_frame α) : s_frame_key_eq ls ls ↔ True := by cases ls <;> simp [s_frame_key_eq]
/- HOL4: ∀ls. s_frame_val_eq ls ls ⇔ T -/
theorem s_frame_val_eq_refl {α : Type} (ls : stack_frame α) : s_frame_val_eq ls ls ↔ True := by cases ls <;> simp [s_frame_val_eq]
/- HOL4: ∀a b c. s_frame_key_eq a b ∧ s_frame_key_eq b c ⇒ s_frame_key_eq a c -/
theorem s_frame_key_eq_trans {α : Type} (a b c : stack_frame α) : s_frame_key_eq a b ∧ s_frame_key_eq b c → s_frame_key_eq a c := by
  cases a <;> cases b <;> cases c <;> simp_all [s_frame_key_eq]
/- HOL4: ∀a b c. s_frame_val_eq a b ∧ s_frame_val_eq b c ⇒ s_frame_val_eq a c -/
theorem s_frame_val_eq_trans {α : Type} (a b c : stack_frame α) : s_frame_val_eq a b ∧ s_frame_val_eq b c → s_frame_val_eq a c := by
  cases a <;> cases b <;> cases c <;> simp_all [s_frame_val_eq]
/- HOL4: ∀a b. s_frame_key_eq a b ⇔ s_frame_key_eq b a -/
theorem s_frame_key_eq_sym {α : Type} (a b : stack_frame α) : s_frame_key_eq a b ↔ s_frame_key_eq b a := by
  cases a <;> cases b <;> simp [s_frame_key_eq, and_left_comm, and_comm, eq_comm]
/- HOL4: ∀a b. s_frame_val_eq a b ⇔ s_frame_val_eq b a -/
theorem s_frame_val_eq_sym {α : Type} (a b : stack_frame α) : s_frame_val_eq a b ↔ s_frame_val_eq b a := by
  cases a <;> cases b <;> simp [s_frame_val_eq, and_left_comm, and_comm, eq_comm]
/- HOL4: ∀ls. s_key_eq ls ls ⇔ T -/
theorem s_key_eq_refl {α : Type} (ls : List (stack_frame α)) : s_key_eq ls ls ↔ True := by induction ls <;> simp [s_key_eq, s_frame_key_eq_refl, *]
/- HOL4: ∀ls. s_val_eq ls ls ⇔ T -/
theorem s_val_eq_refl {α : Type} (ls : List (stack_frame α)) : s_val_eq ls ls ↔ True := by induction ls <;> simp [s_val_eq, s_frame_val_eq_refl, *]
/- HOL4: ∀a b c. s_key_eq a b ∧ s_key_eq b c ⇒ s_key_eq a c -/
theorem s_key_eq_trans {α : Type} (a b c : List (stack_frame α)) : s_key_eq a b ∧ s_key_eq b c → s_key_eq a c := by
  intro h
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [s_key_eq]
  | cons x xs ih =>
    cases b with
    | nil => simp [s_key_eq] at h
    | cons y ys =>
      cases c with
      | nil => simp [s_key_eq] at h
      | cons z zs =>
        rcases h with ⟨⟨hxy, hxs⟩, ⟨hyz, hys⟩⟩
        exact ⟨s_frame_key_eq_trans x y z ⟨hxy, hyz⟩, ih ys zs ⟨hxs, hys⟩⟩
/- HOL4: ∀a b c. s_val_eq a b ∧ s_val_eq b c ⇒ s_val_eq a c -/
theorem s_val_eq_trans {α : Type} (a b c : List (stack_frame α)) : s_val_eq a b ∧ s_val_eq b c → s_val_eq a c := by
  intro h
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [s_val_eq]
  | cons x xs ih =>
    cases b with
    | nil => simp [s_val_eq] at h
    | cons y ys =>
      cases c with
      | nil => simp [s_val_eq] at h
      | cons z zs =>
        rcases h with ⟨⟨hxy, hxs⟩, ⟨hyz, hys⟩⟩
        exact ⟨s_frame_val_eq_trans x y z ⟨hxy, hyz⟩, ih ys zs ⟨hxs, hys⟩⟩
/- HOL4: ∀a b. s_key_eq a b ⇔ s_key_eq b a -/
theorem s_key_eq_sym {α : Type} (a b : List (stack_frame α)) : s_key_eq a b ↔ s_key_eq b a := by
  induction a generalizing b <;> cases b <;> simp [s_key_eq, s_frame_key_eq_sym, *]
/- HOL4: ∀a b. s_val_eq a b ⇔ s_val_eq b a -/
theorem s_val_eq_sym {α : Type} (a b : List (stack_frame α)) : s_val_eq a b ↔ s_val_eq b a := by
  induction a generalizing b <;> cases b <;> simp [s_val_eq, s_frame_val_eq_sym, *]
/- HOL4: ∀s1 s2. s_frame_val_eq s1 s2 ∧ s_frame_key_eq s1 s2 ⇒ s1 = s2 -/
theorem s_frame_val_and_key_eq {α : Type} (s1 s2 : stack_frame α) : s_frame_val_eq s1 s2 ∧ s_frame_key_eq s1 s2 → s1 = s2 := by
  cases s1 with
  | StackFrame n l0 l h =>
    cases s2 with
    | StackFrame n' l0' l' h' =>
      simp only [s_frame_val_eq, s_frame_key_eq]
      rintro ⟨⟨hsnd, hn, hh⟩, ⟨hsfst, hl0, hn', hh'⟩⟩
      have hll : l = l' := Aux.M12PartC.pair_lists_eq l l' hsfst hsnd
      subst n'; subst l0'; subst l'; subst h'
      rfl
/- HOL4: LIST_REL (λa b. P a b ∧ Q a b) l1 l2 ⇔ LIST_REL P l1 l2 ∧ LIST_REL Q l1 l2 -/
theorem LIST_REL_CONJ2 {α β : Type} (P Q : α → β → Prop) (l1 : List α) (l2 : List β) :
  HOL.LIST_REL (fun a b => P a b ∧ Q a b) l1 l2 ↔ HOL.LIST_REL P l1 l2 ∧ HOL.LIST_REL Q l1 l2 := by
  induction l1 generalizing l2 <;> cases l2 <;> simp [HOL.LIST_REL, *]
  constructor <;> rintro ⟨⟨hp,hq⟩, ht⟩ <;> exact ⟨⟨hp, ht.1⟩, ⟨hq, ht.2⟩⟩
theorem _root_.Aux.M12PartC.vS_iff {α : Type} : ∀ (s t : List (stack_frame α)),
    s_val_eq s t ↔ Aux.M12PartC.vS s t
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: s, b :: t => by
    cases a; cases b
    exact and_congr Iff.rfl (Aux.M12PartC.vS_iff s t)
theorem _root_.Aux.M12PartC.kS_iff {α : Type} : ∀ (s t : List (stack_frame α)),
    s_key_eq s t ↔ Aux.M12PartC.kS s t
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: s, b :: t => by
    cases a; cases b
    exact and_congr Iff.rfl (Aux.M12PartC.kS_iff s t)
/- HOL4: ∀s t. s_val_eq s t ∧ s_key_eq s t ⇒ s = t -/
theorem s_val_and_key_eq {α : Type} (s t : List (stack_frame α)) : s_val_eq s t ∧ s_key_eq s t → s = t := by
  rw [Aux.M12PartC.vS_iff, Aux.M12PartC.kS_iff]
  exact fun h => Aux.M12PartC.vkS_eq s t h.1 h.2
/- HOL4: ∀wl st st'. dec_stack wl st = SOME st' ⇒ s_key_eq st st' -/
theorem dec_stack_stack_key_eq {α : Type} (wl : List (word_loc α)) (st st' : List (stack_frame α)) :
    dec_stack wl st = some st' → s_key_eq st st' := by
  rw [Aux.M12PartC.kS_iff]
  exact Aux.M12PartC.dec_kS st wl st'
/- HOL4: ∀s x. gc s = SOME x ⇒ s_key_eq s.stack x.stack -/
theorem gc_s_key_eq {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (x : state α C F) :
    gc s = some x → s_key_eq s.stack x.stack := by
  rw [Aux.M12PartC.kS_iff]
  intro h
  obtain ⟨stk, st, m, rfl, hk⟩ := Aux.M12PartC.gc_inv h
  exact hk
/- HOL4: ∀st st'. s_val_eq st st' ⇒ enc_stack st = enc_stack st' -/
theorem s_val_eq_enc_stack {α : Type} (st st' : List (stack_frame α)) : s_val_eq st st' → enc_stack st = enc_stack st' := by
  rw [Aux.M12PartC.vS_iff]
  exact Aux.M12PartC.enc_vS st st'
/- HOL4: ∀q st st' x. s_val_eq st st' ∧ dec_stack q st = SOME x ⇒ ∃y. dec_stack q st' = SOME y ∧ s_val_eq x y -/
theorem s_val_eq_dec_stack {α : Type} (q : List (word_loc α)) (st st' x : List (stack_frame α)) :
    s_val_eq st st' ∧ dec_stack q st = some x → ∃ y, dec_stack q st' = some y ∧ s_val_eq x y := by
  simp only [Aux.M12PartC.vS_iff]
  exact fun h => Aux.M12PartC.dec_vS st q st' x h.1 h.2
/- HOL4: ∀s x st y. s_val_eq s.stack st ∧ gc s = SOME y ⇒
    ∃z. gc (s with stack := st) = SOME (y with stack := z) ∧
      s_val_eq y.stack z ∧ s_key_eq z st -/
theorem gc_s_val_eq {α C F β : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (x : β) (st : List (stack_frame α)) (y : state α C F) :
    s_val_eq s.stack st ∧ gc s = some y →
      ∃ z : List (stack_frame α),
        gc {s with stack := st} = some {y with stack := z} ∧
          s_val_eq y.stack z ∧ s_key_eq z st := by
  simp only [Aux.M12PartC.vS_iff, Aux.M12PartC.kS_iff]
  rintro ⟨hv, h⟩
  obtain ⟨stk, h1, h2, h3⟩ := Aux.M12PartC.gc_vS (s := s) (t := {s with stack := st}) rfl rfl rfl rfl hv h
  obtain ⟨stk', st', m, rfl, _⟩ := Aux.M12PartC.gc_inv h
  exact ⟨stk, h1, h2, Aux.M12PartC.kS_symm h3⟩
/- HOL4: ∀s tlocs tstack y. s_val_eq s.stack tstack ∧ gc s = SOME y ⇒
    ∃zlocs zstack. gc (s with <|stack := tstack; locals := tlocs|>) =
      SOME (y with <|stack := zstack; locals := zlocs|>) ∧
      s_val_eq y.stack zstack ∧ s_key_eq zstack tstack -/
theorem gc_s_val_eq_word_state {α C F : Type} [Nonempty C] [Nonempty F]
    (s y : state α C F) (tlocs : HOL.num_map (word_loc α))
    (tstack : List (stack_frame α)) :
    s_val_eq s.stack tstack ∧ gc s = some y →
      ∃ zlocs : HOL.num_map (word_loc α), ∃ zstack : List (stack_frame α),
        gc {s with stack := tstack, locals := tlocs} =
            some {y with stack := zstack, locals := zlocs} ∧
          s_val_eq y.stack zstack ∧ s_key_eq zstack tstack := by
  simp only [Aux.M12PartC.vS_iff, Aux.M12PartC.kS_iff]
  rintro ⟨hv, h⟩
  obtain ⟨stk, h1, h2, h3⟩ := Aux.M12PartC.gc_vS (s := s) (t := {s with stack := tstack, locals := tlocs})
    rfl rfl rfl rfl hv h
  obtain ⟨stk', st', m, rfl, _⟩ := Aux.M12PartC.gc_inv h
  exact ⟨tlocs, stk, h1, h2, Aux.M12PartC.kS_symm h3⟩
/- HOL4: ∀s t s'. s.gc_fun = t.gc_fun ∧ s.memory = t.memory ∧
    s.mdomain = t.mdomain ∧ s.store = t.store ∧ s_val_eq s.stack t.stack ∧
    s.stack_size = t.stack_size ∧ s.stack_max = t.stack_max ∧
    s.stack_limit = t.stack_limit ∧ gc s = SOME s' ⇒
    ∃t'. gc t = SOME t' ∧ s_val_eq s'.stack t'.stack ∧
      s_key_eq t.stack t'.stack ∧ t'.memory = s'.memory ∧
      t'.store = s'.store ∧ t'.stack_size = s'.stack_size ∧
      t'.stack_max = s'.stack_max ∧ t'.stack_limit = s'.stack_limit -/
theorem gc_s_val_eq_gen {α C F C' F' : Type} [Nonempty C] [Nonempty F]
    (s s' : state α C F) (t : state α C' F') :
    s.gc_fun = t.gc_fun ∧ s.memory = t.memory ∧ s.mdomain = t.mdomain ∧
      s.store = t.store ∧ s_val_eq s.stack t.stack ∧
      s.stack_size = t.stack_size ∧ s.stack_max = t.stack_max ∧
      s.stack_limit = t.stack_limit ∧ gc s = some s' →
      ∃ t' : state α C' F', gc t = some t' ∧ s_val_eq s'.stack t'.stack ∧
        s_key_eq t.stack t'.stack ∧ t'.memory = s'.memory ∧
        t'.store = s'.store ∧ t'.stack_size = s'.stack_size ∧
        t'.stack_max = s'.stack_max ∧ t'.stack_limit = s'.stack_limit := by
  simp only [Aux.M12PartC.vS_iff, Aux.M12PartC.kS_iff]
  rintro ⟨h1, h2, h3, h4, hv, h5, h6, h7, h⟩
  obtain ⟨stk, g1, g2, g3⟩ := Aux.M12PartC.gc_vS h1 h2 h3 h4 hv h
  obtain ⟨stk', st', m, rfl, _⟩ := Aux.M12PartC.gc_inv h
  exact ⟨_, g1, g2, g3, rfl, rfl, h5.symm, h6.symm, h7.symm⟩
/- HOL4: ∀x b s t. s_key_eq (push_env x b s).stack t.stack ⇒
    ∃n l ls opt. t.stack = StackFrame n (toAList (FST x)) l opt::ls ∧
      ∃y. pop_env t = SOME y ∧ y.locals = union (fromAList l)
      (fromAList (toAList (FST x))) ∧ domain (SND x) ∪ domain (FST x) =
      domain y.locals ∧ s_key_eq s.stack y.stack -/
theorem push_env_pop_env_s_key_eq {α C F C' F' : Type} [Nonempty C] [Nonempty F]
    (x : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (b : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) (t : state α C' F') :
    s_key_eq (push_env x b s).stack t.stack →
      ∃ n l ls opt,
        t.stack = .StackFrame n (sptree.toAList x.1) l opt :: ls ∧
          ∃ y : state α C' F',
            pop_env t = some y ∧
            y.locals = sptree.union (sptree.fromAList l)
              (sptree.fromAList (sptree.toAList x.1)) ∧
            HOL.UNION (sptree.domain x.2) (sptree.domain x.1) =
              sptree.domain y.locals ∧ s_key_eq s.stack y.stack := by
  simp only [Aux.M12PartC.kS_iff]
  intro hk
  obtain ⟨l, ls, h1, h2, h3, h4⟩ := Aux.M12PartC.push_pop x b s t hk
  exact ⟨_, l, ls, _, h1, _, h4, rfl,
    (Aux.M12PartC.popF_domain (C := C) (F := F) x s.permute s.locals_size none l h2).symm, h3⟩
/- HOL4: ∀l s t. s.locals = t.locals ⇒ get_vars l s = get_vars l t -/
theorem get_vars_stack_swap {α C F C' F' : Type} [Nonempty C] [Nonempty F]
    (l : List Nat) (s : state α C F) (t : state α C' F') : s.locals = t.locals → get_vars l s = get_vars l t := by
  exact Aux.M12PartC.get_vars_congr2 l s t
/- HOL4: ∀s t. s_val_eq s t ⇒ LENGTH s = LENGTH t -/
theorem s_val_eq_length {α : Type} (s t : List (stack_frame α)) : s_val_eq s t → s.length = t.length := by
  intro h
  induction s generalizing t with
  | nil => cases t <;> simp_all [s_val_eq]
  | cons x xs ih =>
    cases t with
    | nil => simp [s_val_eq] at h
    | cons y ys =>
      simp only [List.length_cons]
      have ht := ih ys h.2
      omega
/- HOL4: ∀s t. s_key_eq s t ⇒ LENGTH s = LENGTH t -/
theorem s_key_eq_length {α : Type} (s t : List (stack_frame α)) : s_key_eq s t → s.length = t.length := by
  intro h
  induction s generalizing t with
  | nil => cases t <;> simp_all [s_key_eq]
  | cons x xs ih =>
    cases t with
    | nil => simp [s_key_eq] at h
    | cons y ys =>
      simp only [List.length_cons]
      have ht := ih ys h.2
      omega
/- HOL4: ∀s t x y. s_val_eq s t ∧ s_val_eq x y ⇒ s_val_eq (s ++ x) (t ++ y) -/
theorem s_val_eq_APPEND {α : Type} (s t x y : List (stack_frame α)) : s_val_eq s t ∧ s_val_eq x y → s_val_eq (s ++ x) (t ++ y) := by
  simp only [Aux.M12PartC.vS_iff]
  exact fun h => Aux.M12PartC.lr_append h.1 h.2
/- HOL4: ∀s t. s_val_eq s t ⇒ s_val_eq (REVERSE s) (REVERSE t) -/
theorem s_val_eq_REVERSE {α : Type} (s t : List (stack_frame α)) : s_val_eq s t → s_val_eq s.reverse t.reverse := by
  simp only [Aux.M12PartC.vS_iff]
  exact Aux.M12PartC.lr_reverse
/- HOL4: ∀s t n. s_val_eq s t ⇒ s_val_eq (TAKE n s) (TAKE n t) -/
theorem s_val_eq_TAKE {α : Type} (s t : List (stack_frame α)) (n : Nat) : s_val_eq s t → s_val_eq (s.take n) (t.take n) := by
  simp only [Aux.M12PartC.vS_iff]
  exact Aux.M12PartC.lr_take n
/- HOL4: ∀s t n. s_val_eq s t ⇒ s_val_eq (LASTN n s) (LASTN n t) -/
theorem s_val_eq_LASTN {α : Type} (s t : List (stack_frame α)) (n : Nat) : s_val_eq s t → s_val_eq (HOL.LASTN n s) (HOL.LASTN n t) := by
  simp only [Aux.M12PartC.vS_iff]
  exact Aux.M12PartC.lr_lastn n
/- HOL4: ∀s t x y. s_key_eq s t ∧ s_key_eq x y ⇒ s_key_eq (s ++ x) (t ++ y) -/
theorem s_key_eq_APPEND {α : Type} (s t x y : List (stack_frame α)) : s_key_eq s t ∧ s_key_eq x y → s_key_eq (s ++ x) (t ++ y) := by
  simp only [Aux.M12PartC.kS_iff]
  exact fun h => Aux.M12PartC.lr_append h.1 h.2
/- HOL4: ∀s t. s_key_eq s t ⇒ s_key_eq (REVERSE s) (REVERSE t) -/
theorem s_key_eq_REVERSE {α : Type} (s t : List (stack_frame α)) : s_key_eq s t → s_key_eq s.reverse t.reverse := by
  simp only [Aux.M12PartC.kS_iff]
  exact Aux.M12PartC.lr_reverse
/- HOL4: ∀s t n. s_key_eq s t ⇒ s_key_eq (TAKE n s) (TAKE n t) -/
theorem s_key_eq_TAKE {α : Type} (s t : List (stack_frame α)) (n : Nat) : s_key_eq s t → s_key_eq (s.take n) (t.take n) := by
  simp only [Aux.M12PartC.kS_iff]
  exact Aux.M12PartC.lr_take n
/- HOL4: ∀s t n. s_key_eq s t ⇒ s_key_eq (LASTN n s) (LASTN n t) -/
theorem s_key_eq_LASTN {α : Type} (s t : List (stack_frame α)) (n : Nat) : s_key_eq s t → s_key_eq (HOL.LASTN n s) (HOL.LASTN n t) := by
  simp only [Aux.M12PartC.kS_iff]
  exact Aux.M12PartC.lr_lastn n
/- HOL4: ∀a b c d. s_key_eq (a::b) (c::d) ⇒ s_key_eq b d -/
theorem s_key_eq_tail {α : Type} (a c : stack_frame α)
    (b d : List (stack_frame α)) :
    s_key_eq (a :: b) (c :: d) → s_key_eq b d := by exact And.right
/- HOL4: ∀a b c d. s_val_eq (a::b) (c::d) ⇒ s_val_eq b d -/
theorem s_val_eq_tail {α : Type} (a c : stack_frame α) (b d : List (stack_frame α)) : s_val_eq (a :: b) (c :: d) → s_val_eq b d := by exact And.right
/- HOL4: ∀s t n m e0 e y xs. s_key_eq s t ∧ LASTN n s = StackFrame m e0 e (SOME y)::xs ⇒ ∃e' ls. LASTN n t = StackFrame m e0 e' (SOME y)::ls ∧ MAP FST e' = MAP FST e ∧ s_key_eq xs ls -/
theorem s_key_eq_LASTN_exists {α : Type} (s t : List (stack_frame α)) (n : Nat) (m : Option Nat) (e0 e : List (Nat × word_loc α)) (y : Nat × Nat × Nat) (xs : List (stack_frame α)) :
    s_key_eq s t ∧ HOL.LASTN n s = .StackFrame m e0 e (some y) :: xs →
      ∃ e' ls, HOL.LASTN n t = .StackFrame m e0 e' (some y) :: ls ∧ e'.map Prod.fst = e.map Prod.fst ∧ s_key_eq xs ls := by
  simp only [Aux.M12PartC.kS_iff]
  rintro ⟨h, hl⟩
  obtain ⟨e', ls, h1, h2, h3⟩ := Aux.M12PartC.lastn_kS h hl
  exact ⟨e', ls, h1, h2.symm, h3⟩
/- HOL4: ∀s t n m e0 e y xs. s_val_eq s t ∧
    LASTN n s = StackFrame m e0 e (SOME y)::xs ⇒
    ∃e0' e' ls. LASTN n t = StackFrame m e0' e' (SOME y)::ls ∧
      MAP SND e' = MAP SND e ∧ s_val_eq xs ls -/
theorem s_val_eq_LASTN_exists {α : Type} (s t : List (stack_frame α))
    (n : Nat) (m : Option Nat) (e0 e : List (Nat × word_loc α)) (y : Nat × Nat × Nat)
    (xs : List (stack_frame α)) :
    s_val_eq s t ∧ HOL.LASTN n s = .StackFrame m e0 e (some y) :: xs →
      ∃ e0' e' ls,
        HOL.LASTN n t = .StackFrame m e0' e' (some y) :: ls ∧
          e'.map Prod.snd = e.map Prod.snd ∧ s_val_eq xs ls := by
  simp only [Aux.M12PartC.vS_iff]
  rintro ⟨h, hl⟩
  obtain ⟨e0', e', ls, h1, h2, h3⟩ := Aux.M12PartC.lastn_vS h hl
  exact ⟨e0', e', ls, h1, h2.symm, h3⟩
/- HOL4: ∀n xs. n = LENGTH xs ⇒ LASTN n xs = xs -/
theorem LASTN_LENGTH_cond {α : Type} (n : Nat) (xs : List α) :
    n = xs.length → HOL.LASTN n xs = xs := by
  intro h
  exact misc.LASTN_LENGTH_LESS_EQ xs n (Nat.le_of_eq h.symm)
/- HOL4: x with handler := x.handler = x -/
theorem handler_eq {α C F : Type} (x : state α C F) : {x with handler := x.handler} = x := by
  cases x
  rfl
/- HOL4: ∀xs ys. s_val_eq xs ys ⇒ stack_size xs = stack_size ys -/
theorem s_val_eq_stack_size {α : Type} (xs ys : List (stack_frame α)) : s_val_eq xs ys → stack_size xs = stack_size ys := by
  rw [Aux.M12PartC.vS_iff]
  exact Aux.M12PartC.vS_size
/- HOL4: ∀xs ys. s_key_eq xs ys ⇒ stack_size xs = stack_size ys -/
theorem s_key_eq_stack_size {α : Type} (xs ys : List (stack_frame α)) : s_key_eq xs ys → stack_size xs = stack_size ys := by
  rw [Aux.M12PartC.kS_iff]
  exact Aux.M12PartC.kS_size
/- HOL4: ∀stk stk' frm. s_val_eq stk stk' ⇒ stack_size (frm::stk) = stack_size (frm::stk') -/
theorem s_val_append_eq_stack_size {α : Type} (stk stk' : List (stack_frame α)) (frm : stack_frame α) : s_val_eq stk stk' → stack_size (frm :: stk) = stack_size (frm :: stk') := by
  intro h
  rw [Aux.M12PartC.ssize_cons, Aux.M12PartC.ssize_cons, s_val_eq_stack_size stk stk' h]
/- HOL4: ∀c s. case evaluate (c,s) of ... -/
theorem evaluate_stack_swap {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s : state α C F) :
    (match evaluate (c,s) with
    | (some .Error,s1) => True
    | (some (.FinalFFI e),s1) => s1.stack = [] ∧ s1.locals = HOL.LN ∧
        ∀ xs, s_val_eq s.stack xs → evaluate (c,{s with stack := xs}) =
          (some (.FinalFFI e),s1)
    | (some .TimeOut,s1) => s1.stack = [] ∧ s1.locals = HOL.LN ∧
        ∀ xs, s_val_eq s.stack xs → evaluate (c,{s with stack := xs}) =
          (some .TimeOut,s1)
    | (some .NotEnoughSpace,s1) => s1.stack = [] ∧ s1.locals = HOL.LN ∧
        ∀ xs, s_val_eq s.stack xs → evaluate (c,{s with stack := xs}) =
          (some .NotEnoughSpace,s1)
    | (some (.Result v13 v14),s1) => s_key_eq s.stack s1.stack ∧
        s1.handler = s.handler ∧ ∀ xs, s_val_eq s.stack xs →
          ∃ st, evaluate (c,{s with stack := xs}) =
            (some (.Result v13 v14),{s1 with stack := st}) ∧
            s_val_eq s1.stack st ∧ s_key_eq xs st
    | (some (.Exception x y),s1) => s.handler < s.stack.length ∧
        ∃ (e0 e : List (Nat × word_loc α)) (n : Nat × Nat × Nat) (ls : List (stack_frame α))
          (m : Option Nat) (lss : List (Nat × word_loc α)),
          HOL.LASTN (s.handler + 1) s.stack = .StackFrame m e0 e (some n) :: ls ∧
          HOL.Abbrev (m = s1.locals_size) ∧
          (e.map Prod.fst = lss.map Prod.fst ∧
            s1.locals = sptree.union (sptree.fromAList lss) (sptree.fromAList e0)) ∧
          s_key_eq s1.stack ls ∧ s1.handler = n.1 ∧
          ∀ xs e0' e' ls',
            HOL.LASTN (s.handler + 1) xs = .StackFrame m e0' e' (some n) :: ls' ∧
            s_val_eq s.stack xs →
              ∃ st locs,
                evaluate (c,{s with stack := xs}) =
                  (some (.Exception x y),{s1 with stack := st, handler := n.1, locals := locs}) ∧
                (∃ lss' : List (Nat × word_loc α),
                  e'.map Prod.fst = lss'.map Prod.fst ∧
                  locs = sptree.union (sptree.fromAList lss') (sptree.fromAList e0') ∧
                  lss.map Prod.snd = lss'.map Prod.snd) ∧
                s_val_eq s1.stack st ∧ s_key_eq ls' st
    | (some (.Break v),s1) => s_key_eq s.stack s1.stack ∧
        s1.handler = s.handler ∧ ∀ xs, s_val_eq s.stack xs →
          ∃ st, evaluate (c,{s with stack := xs}) =
            (some (.Break v),{s1 with stack := st}) ∧
            s_val_eq s1.stack st ∧ s_key_eq xs st
    | (some (.Continue v),s1) => s_key_eq s.stack s1.stack ∧
        s1.handler = s.handler ∧ ∀ xs, s_val_eq s.stack xs →
          ∃ st, evaluate (c,{s with stack := xs}) =
            (some (.Continue v),{s1 with stack := st}) ∧
            s_val_eq s1.stack st ∧ s_key_eq xs st
    | (none,s1) => s_key_eq s.stack s1.stack ∧ s1.handler = s.handler ∧
        ∀ xs, s_val_eq s.stack xs → ∃ st, evaluate (c,{s with stack := xs}) =
          (none,{s1 with stack := st}) ∧ s_val_eq s1.stack st ∧ s_key_eq xs st) := by
  simp only [Aux.M12PartC.vS_iff, Aux.M12PartC.kS_iff]
  have H := Aux.M12PartC.SW_all c s
  unfold Aux.M12PartC.SW Aux.M12PartC.Sw at H
  dsimp only at H
  generalize evaluate (c,s) = r at H ⊢
  obtain ⟨r, s1⟩ := r
  dsimp only at H
  rcases H with e | ⟨a, H⟩ | ⟨a, H⟩ | ⟨x, y, e, hl, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, H⟩
  · subst e; trivial
  · rcases r with _ | r
    · exact a.elim
    · cases r <;> first | exact a.elim | exact H
  · rcases r with _ | r
    · exact H
    · cases r <;> first | exact a.elim | exact H
  · subst e
    dsimp only
    refine ⟨hl, e0, e1, n, ls, s1.locals_size, lss, h1, rfl, ⟨h2, h3⟩, h4, h5, ?_⟩
    rintro xs e0' e' ls' ⟨g1, g2⟩
    obtain ⟨st, lss', k1, k2, k3, k4, k5⟩ := H xs e0' e' ls' g1 g2
    exact ⟨st, _, by rw [← h5]; exact k1, ⟨lss', k2, rfl, k3⟩, k4, k5⟩
/- HOL4: ∀prog st perm. (let (res,rst) = evaluate (prog,st) in
    res ≠ SOME Error ⇒ ∃perm'. evaluate (prog,st with permute := perm') =
      (res,rst with permute := perm)) -/
theorem permute_swap_lemma {α C F : Type} [Nonempty C] [Nonempty F]
    (prog : wordLang.prog) (st : state α C F) (perm : Nat → Nat → Nat) :
    (let (res,rst) := evaluate (prog,st)
     res ≠ some .Error → ∃ perm',
       evaluate (prog,{st with permute := perm'}) = (res,{rst with permute := perm})) :=
  fun h => (Aux.M12PartC.PM_all prog st).elim (fun e => (h e).elim) (fun H => H perm)
/- HOL4: ∀ls x. the_words ls = SOME x ⇒ EVERY IS_SOME ls -/
theorem the_words_EVERY_IS_SOME {α : Type} (ls : List (Option (word_loc α)))
    (x : List (HOL.word α)) :
    the_words ls = some x → ∀ z ∈ ls, z.isSome := by
  intro h
  induction ls generalizing x with
  | nil => simp
  | cons a as ih =>
      cases a with
      | none => simp [the_words] at h
      | some v =>
          cases v with
          | Loc l n => simp [the_words] at h
          | Word w =>
              cases ht : the_words as with
              | none => simp [the_words, ht] at h
              | some ws =>
                  simp [the_words, ht] at h
                  subst x
                  intro z hz
                  simp only [List.mem_cons] at hz
                  rcases hz with rfl | hz
                  · rfl
                  · exact ih ws ht z hz
/- HOL4: ∀ls vs. get_vars ls st = SOME vs ∧ EVERY (λx. x < temp) ls ∧
    locals_rel temp st.locals loc ⇒ get_vars ls (st with locals := loc) = SOME vs -/
theorem locals_rel_get_vars {α C F : Type} [Nonempty C] [Nonempty F]
    (ls : List Nat) (vs : List (word_loc α)) (st : state α C F)
    (temp : Nat) (loc : HOL.num_map (word_loc α)) :
    get_vars ls st = some vs ∧ (∀ x ∈ ls, x < temp) ∧
      locals_rel temp st.locals loc → get_vars ls {st with locals := loc} = some vs := by
  rintro ⟨h1, h2, h3⟩
  exact (Aux.M12PartC.LR_gets h3 h2).trans h1
/- HOL4: ∀ls vs s t. locals_rel temp s t ∧ EVERY (λx. x < temp) ls ⇒
    locals_rel temp (alist_insert ls vs s) (alist_insert ls vs t) -/
theorem locals_rel_alist_insert {α : Type} (ls : List Nat) (vs : List (word_loc α))
    (s t : HOL.num_map (word_loc α)) (temp : Nat) :
    locals_rel temp s t ∧ (∀ x ∈ ls, x < temp) →
      locals_rel temp (sptree.alist_insert ls vs s) (sptree.alist_insert ls vs t) := by
  rintro ⟨h, _⟩
  exact Aux.M12PartC.LR_alist ls vs h
/- HOL4: r < temp ∧ get_var r st = SOME x ∧ locals_rel temp st.locals loc ⇒
    get_var r (st with locals := loc) = SOME x -/
theorem locals_rel_get_var {α C F : Type} [Nonempty C] [Nonempty F]
    (r temp : Nat) (x : word_loc α) (st : state α C F) (loc : HOL.num_map (word_loc α)) :
    r < temp ∧ get_var r st = some x ∧ locals_rel temp st.locals loc →
      get_var r {st with locals := loc} = some x := by
  rintro ⟨h1, h2, h3⟩
  exact (Aux.M12PartC.LR_get h3 h1).trans h2
/- HOL4: r < temp ∧ locals_rel temp st.locals loc ⇒
    get_var r (st with locals := loc) = get_var r st -/
theorem locals_rel_get_var_simp {α C F : Type} [Nonempty C] [Nonempty F]
    (r temp : Nat) (st : state α C F) (loc : HOL.num_map (word_loc α)) :
    r < temp ∧ locals_rel temp st.locals loc →
      get_var r {st with locals := loc} = get_var r st := by
  intro h
  exact (h.2 r h.1).symm
/- HOL4: EVERY (λx. x < temp) l ∧ locals_rel temp st.locals loc ⇒
    get_vars l (st with locals := loc) = get_vars l st -/
theorem locals_rel_get_vars_simp {α C F : Type} [Nonempty C] [Nonempty F]
    (l : List Nat) (temp : Nat) (st : state α C F) (loc : HOL.num_map (word_loc α)) :
    (∀ x ∈ l, x < temp) ∧ locals_rel temp st.locals loc →
      get_vars l {st with locals := loc} = get_vars l st := by
  intro h
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rcases h with ⟨hall, hrel⟩
      have hbound : x < temp := hall x (by simp)
      have hlookup : sptree.lookup x loc = sptree.lookup x st.locals := (hrel x hbound).symm
      have htail : ∀ z ∈ xs, z < temp := fun z hz => hall z (by simp [hz])
      have hrec := ih ⟨htail, hrel⟩
      simp [get_vars, get_var, hlookup, hrec]
/- HOL4: every_var_imm (λx. x < temp) r ∧ get_var_imm r st = SOME x ∧
    locals_rel temp st.locals loc ⇒ get_var_imm r (st with locals := loc) = SOME x -/
theorem locals_rel_get_var_imm {α C F : Type} [Nonempty C] [Nonempty F]
    (r : asm.reg_imm) (x : word_loc α) (temp : Nat) (st : state α C F)
    (loc : HOL.num_map (word_loc α)) :
    every_var_imm (fun x => x < temp) r ∧ get_var_imm r st = some x ∧
      locals_rel temp st.locals loc → get_var_imm r {st with locals := loc} = some x := by
  rintro ⟨h1, h2, h3⟩
  exact (Aux.M12PartC.LR_imm h3 h1).trans h2
/- HOL4: every_var_imm (λx. x < temp) r ∧ locals_rel temp st.locals loc ⇒
    get_var_imm r (st with locals := loc) = get_var_imm r st -/
theorem locals_rel_get_var_imm_simp {α C F : Type} [Nonempty C] [Nonempty F]
    (r : asm.reg_imm) (temp : Nat) (st : state α C F) (loc : HOL.num_map (word_loc α)) :
    every_var_imm (fun x => x < temp) r ∧ locals_rel temp st.locals loc →
      get_var_imm r {st with locals := loc} = get_var_imm r st := by
  rintro ⟨h1, h3⟩
  exact Aux.M12PartC.LR_imm h3 h1
/- HOL4: ∀s exp w. every_var_exp (λx. x < temp) exp ∧ word_exp s exp = SOME w ∧
    locals_rel temp s.locals loc ⇒ word_exp (s with locals := loc) exp = SOME w -/
theorem locals_rel_word_exp {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (exp : wordLang.exp) (w : word_loc α) (temp : Nat)
    (loc : HOL.num_map (word_loc α)) :
    every_var_exp (fun x => x < temp) exp ∧ word_exp s exp = some w ∧
      locals_rel temp s.locals loc → word_exp {s with locals := loc} exp = some w := by
  rintro ⟨h1, h2, h3⟩
  exact (Aux.M12PartC.LR_exp h3 exp h1).trans h2
/- HOL4: ∀s exp w. every_var_exp (λx. x < temp) exp ∧ locals_rel temp s.locals loc ⇒
    word_exp (s with locals := loc) exp = word_exp s exp -/
theorem locals_rel_word_exp_simp {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (exp : wordLang.exp) (w : word_loc α) (temp : Nat)
    (loc : HOL.num_map (word_loc α)) :
    every_var_exp (fun x => x < temp) exp ∧ locals_rel temp s.locals loc →
      word_exp {s with locals := loc} exp = word_exp s exp := by
  rintro ⟨h1, h3⟩
  exact Aux.M12PartC.LR_exp h3 exp h1
/- HOL4: ∀n s t. locals_rel temp s t ⇒ locals_rel temp (insert n v s) (insert n v t) -/
theorem locals_rel_set_var {α : Type} (n : Nat) (v : word_loc α)
    (s t : HOL.num_map (word_loc α)) (temp : Nat) :
    locals_rel temp s t → locals_rel temp (sptree.insert n v s) (sptree.insert n v t) := by
  intro h
  exact Aux.M12PartC.LR_insert n v h
/- HOL4: ∀n s t. locals_rel temp s t ⇒ locals_rel temp (delete n s) (delete n t) -/
theorem locals_rel_delete {α : Type} (n : Nat) (s t : HOL.num_map (word_loc α)) (temp : Nat) :
    locals_rel temp s t → locals_rel temp (sptree.delete n s) (sptree.delete n t) := by
  intro h
  exact Aux.M12PartC.LR_delete n h
/- HOL4: locals_rel temp loc loc' ∧ every_name (λx. x < temp) names ∧ cut_envs names loc = SOME x ⇒
    cut_envs names loc' = SOME x -/
theorem locals_rel_cut_envs {α : Type} (names : wordLang.cutsets)
    (loc loc' : HOL.num_map (word_loc α)) (x : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (temp : Nat) :
    locals_rel temp loc loc' ∧ every_name (fun x => x < temp) names ∧ cut_envs names loc = some x →
      cut_envs names loc' = some x := by
  rintro ⟨h1, h2, h3⟩
  exact (Aux.M12PartC.LR_cut h1 h2).symm.trans h3
/- HOL4: locals_rel temp loc loc' ∧ every_name (λx. x < temp) names ∧ cut_env names loc = SOME x ⇒
    cut_env names loc' = SOME x -/
theorem locals_rel_cut_env {α : Type} (names : wordLang.cutsets)
    (loc loc' x : HOL.num_map (word_loc α)) (temp : Nat) :
    locals_rel temp loc loc' ∧ every_name (fun x => x < temp) names ∧ cut_env names loc = some x →
      cut_env names loc' = some x := by
  rintro ⟨h1, h2, h3⟩
  exact (Aux.M12PartC.LR_cute h1 h2).symm.trans h3
/- HOL4: ∀prog st res rst loc temp. evaluate ... -/
theorem locals_rel_evaluate_thm {α C F : Type} [Nonempty C] [Nonempty F]
    (prog : wordLang.prog) (st : state α C F) (res : Option (result α)) (rst : state α C F)
    (loc : HOL.num_map (word_loc α)) (temp : Nat) :
    evaluate (prog,st) = (res,rst) ∧ res ≠ some .Error ∧
      every_var (HOL.dimindex α) (fun x => x < temp) prog ∧ locals_rel temp st.locals loc →
      ∃ loc', evaluate (prog,{st with locals := loc}) = (res,{rst with locals := loc'}) ∧
        match res with
        | none => locals_rel temp rst.locals loc'
        | some (.Break _) | some (.Continue _) => locals_rel temp rst.locals loc'
        | _ => rst.locals = loc' := by
  rintro ⟨h1, h2, h3, h4⟩
  have H := Aux.M12PartC.Lc_all temp prog st loc h4 h3
  rw [h1] at H
  rcases H with H | ⟨loc', H, a, b⟩
  · exact (h2 H).elim
  · refine ⟨loc', H, ?_⟩
    rcases res with _ | r
    · exact a
    · cases r <;> first | exact a | exact b (fun h => h)
/- HOL4: (push_env y opt (dec_clock t)).stack_max = (push_env y opt t).stack_max ∧
    (push_env y opt (dec_clock t)).stack = (push_env y opt t).stack -/
theorem push_env_dec_clock_stack {α C F : Type} [Nonempty C] [Nonempty F]
    (y : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (opt : Option (Nat × wordLang.prog × Nat × Nat)) (t : state α C F) :
    (push_env y opt (dec_clock t)).stack_max = (push_env y opt t).stack_max ∧
      (push_env y opt (dec_clock t)).stack = (push_env y opt t).stack := by
  simp [push_env, dec_clock]
/- HOL4: ∀v x s t. set_store v x s = t ∧
    option_le (OPTION_MAP2 (+) (stack_size s.stack) s.locals_size) s.stack_max ⇒
    option_le (OPTION_MAP2 (+) (stack_size t.stack) t.locals_size) t.stack_max -/
theorem set_store_stack_max_greater_bound {α C F : Type} [Nonempty C] [Nonempty F]
    (v : store_name) (x : word_loc α) (s t : state α C F) :
    set_store v x s = t ∧
      backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) s.locals_size) s.stack_max →
      backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size t.stack) t.locals_size) t.stack_max := by
  rintro ⟨rfl, h⟩
  exact h
/- HOL4: ∀stk sz. stack_size stk = SOME sz ⇒ 1 ≤ sz -/
theorem stack_size_some_at_least_one {α : Type} (stk : List (stack_frame α)) (sz : Nat) : stack_size stk = some sz → 1 ≤ sz := by
  induction stk generalizing sz with
  | nil => intro h; simp [stack_size] at h; omega
  | cons f fs ih =>
      intro h
      rw [Aux.M12PartC.stack_cons] at h
      cases hf : stack_size_frame f with
      | none => simp [HOL.OPTION_MAP2, hf] at h
      | some a =>
        cases hs : stack_size fs with
        | none => simp [HOL.OPTION_MAP2, hf, hs] at h
        | some b =>
            simp [HOL.OPTION_MAP2, hf, hs] at h
            have hb := ih (sz := b) hs
            omega
/- HOL4: ∀args sz env handler s. option_le
    (OPTION_MAP2 (+) (stack_size (call_env args sz (push_env env handler s)).stack)
      (call_env args sz (push_env env handler s)).locals_size)
    (call_env args sz (push_env env handler s)).stack_max -/
theorem push_call_option_le_stack_max_preserved {α C F : Type} [Nonempty C] [Nonempty F]
    (args : List (word_loc α)) (sz : Option Nat)
    (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    backendProps.option_le (HOL.OPTION_MAP2 (· + ·)
      (stack_size (call_env args sz (push_env env handler s)).stack)
      (call_env args sz (push_env env handler s)).locals_size)
      (call_env args sz (push_env env handler s)).stack_max := by
  exact Aux.M12PartC.ole_max_r
/- HOL4: ∀s t. option_le (OPTION_MAP2 (+) (stack_size s.stack) s.locals_size)
    s.stack_max ∧ pop_env s = SOME t ⇒ option_le
    (OPTION_MAP2 (+) (stack_size t.stack) t.locals_size) t.stack_max -/
theorem pop_env_option_le_stack_max_preserved {α C F : Type} [Nonempty C] [Nonempty F]
    (s t : state α C F) :
    backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) s.locals_size) s.stack_max ∧
      pop_env s = some t →
      backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size t.stack) t.locals_size) t.stack_max := by
  rintro ⟨hs, h⟩
  obtain ⟨⟨m, e0, e, o⟩, xs, h1, rfl⟩ := Aux.M12PartC.pop_inv h
  have h2 := Aux.M12PartC.okM_stack hs
  rw [h1] at h2
  exact Aux.M12PartC.ole_frame h2
/- HOL4: ∀xs stk stk' x. dec_stack xs stk = SOME stk' ∧ stack_size stk = SOME x ⇒ stack_size stk' ≠ NONE -/
theorem dec_stack_stack_size_some_not_none {α : Type} (xs : List (word_loc α)) (stk stk' : List (stack_frame α)) (x : Nat) : dec_stack xs stk = some stk' ∧ stack_size stk = some x → stack_size stk' ≠ none := by
  rintro ⟨h, hs⟩
  rw [← Aux.M12PartC.kS_size (Aux.M12PartC.dec_kS _ _ _ h), hs]
  exact Option.some_ne_none x
/- HOL4: ∀xs stk stk'. dec_stack xs stk = SOME stk' ∧ stack_size stk ≠ NONE ⇒ stack_size stk' ≠ NONE -/
theorem dec_stack_stack_size_not_none_not_none {α : Type} (xs : List (word_loc α)) (stk stk' : List (stack_frame α)) : dec_stack xs stk = some stk' ∧ stack_size stk ≠ none → stack_size stk' ≠ none := by
  rintro ⟨h, hs⟩
  rw [← Aux.M12PartC.kS_size (Aux.M12PartC.dec_kS _ _ _ h)]
  exact hs
/- HOL4: ∀xs stk stk' x y. dec_stack xs stk = SOME stk' ∧ stack_size stk = SOME x ∧ stack_size stk' = SOME y ⇒ y ≤ x -/
theorem dec_stack_stack_size_some_leq {α : Type} (xs : List (word_loc α)) (stk stk' : List (stack_frame α)) (x y : Nat) : dec_stack xs stk = some stk' ∧ stack_size stk = some x ∧ stack_size stk' = some y → y ≤ x := by
  rintro ⟨h, hs, hs'⟩
  rw [← Aux.M12PartC.kS_size (Aux.M12PartC.dec_kS _ _ _ h), hs] at hs'
  cases hs'
  exact Nat.le_refl _
/- HOL4: ∀s p. option_le (OPTION_MAP2 (+) (stack_size s.stack) s.locals_size)
    s.stack_max ⇒ let t = flush_state p s in option_le
      (OPTION_MAP2 (+) (stack_size t.stack) t.locals_size) t.stack_max -/
theorem flush_state_option_le_stack_max_preserved {α C F : Type} [Nonempty C] [Nonempty F]
    (s : state α C F) (p : Bool) :
    backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) s.locals_size) s.stack_max →
      let t := flush_state p s
      backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size t.stack) t.locals_size) t.stack_max := by
  intro h
  cases p with
  | false =>
    have h2 := Aux.M12PartC.okM_stack h
    have e : flush_state (false = true) s = {s with locals := HOL.LN, locals_size := some 0} := by
      simp [flush_state]
    dsimp only
    rw [e]
    show backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) (some 0)) s.stack_max
    revert h2
    cases stack_size s.stack <;> exact fun h => h
  | true =>
    have e : flush_state (true = true) s = flush_state True s := by simp [flush_state]
    dsimp only
    rw [e]
    exact Aux.M12PartC.okM_flush (Aux.M12PartC.okM_one h)
/- HOL4: ∀n stack stack' x. LASTN n stack = stack' ∧ stack_size stack = SOME x ∧
    n ≤ LENGTH stack ⇒ ∃y. stack_size stack' = SOME y ∧ y ≤ x -/
theorem LASTN_stack_size_SOME {α : Type} (n : Nat)
    (stack stack' : List (stack_frame α)) (x : Nat) :
    HOL.LASTN n stack = stack' ∧ stack_size stack = some x ∧ n ≤ stack.length →
      ∃ y, stack_size stack' = some y ∧ y ≤ x := by
  rintro ⟨rfl, h, _⟩
  exact Aux.M12PartC.ssize_lastn n stack x h
/- HOL4: OPTION_MAP2 $+ m (SOME 0n) = m /\ OPTION_MAP2 $+ (SOME 0n) m = m -/
theorem OPTION_MAP2_ADD_0 (m : Option Nat) :
    HOL.OPTION_MAP2 Nat.add m (some 0) = m ∧ HOL.OPTION_MAP2 Nat.add (some 0) m = m := by
  cases m <;> simp [HOL.OPTION_MAP2]
/- HOL4: option_le (stack_size []) (OPTION_MAP2 (+) (stack_size xs) opt) -/
theorem option_le_stack_size_nil {α : Type} (xs : List (stack_frame α)) (opt : Option Nat) :
    backendProps.option_le (stack_size ([] : List (stack_frame α)))
      (HOL.OPTION_MAP2 (· + ·) (stack_size xs) opt) := by
  cases hs : stack_size xs <;> cases ho : opt <;>
    simp [stack_size, HOL.OPTION_MAP2, backendProps.option_le, hs, ho]
  case some.some a b =>
    have h := stack_size_some_at_least_one xs a hs
    simp [stack_size, HOL.OPTION_MAP2, backendProps.option_le, hs, ho]
    omega
/- HOL4: ∀p s r t. evaluate (p,s) = (r,t) ∧ option_le
    (OPTION_MAP2 (+) (stack_size s.stack) s.locals_size) s.stack_max ⇒
    option_le (OPTION_MAP2 (+) (stack_size t.stack) t.locals_size) t.stack_max -/
theorem evaluate_option_le_stack_max_preserved {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s t : state α C F) (r : Option (result α)) :
    evaluate (p,s) = (r,t) ∧ backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) s.locals_size) s.stack_max →
      backendProps.option_le (HOL.OPTION_MAP2 (· + ·) (stack_size t.stack) t.locals_size) t.stack_max := by
  rintro ⟨h, hs⟩
  have H := Aux.M12PartC.okM_all p s hs
  rw [h] at H
  exact H
/- HOL4: (push_env env handler s).stack_max = OPTION_MAP2 MAX s.stack_max
    (stack_size (push_env env handler s).stack) -/
theorem push_env_stack_max_eq {α C F : Type} [Nonempty C] [Nonempty F]
    (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    (push_env env handler s).stack_max = HOL.OPTION_MAP2 max s.stack_max
      (stack_size (push_env env handler s).stack) := by
  rfl
/- HOL4: option_le s.stack_max (call_env args1 ss s).stack_max -/
theorem call_env_option_le_stack_max {α C F : Type} [Nonempty C] [Nonempty F]
    (args1 : List (word_loc α)) (ss : Option Nat) (s : state α C F) :
    backendProps.option_le s.stack_max (call_env args1 ss s).stack_max := by
  exact Aux.M12PartC.mR_call_env args1 ss s
/- HOL4: option_le s.stack_max (call_env args1 ss (push_env envs handler s)).stack_max -/
theorem call_push_env_option_le_stack_max {α C F : Type} [Nonempty C] [Nonempty F]
    (args1 : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    backendProps.option_le s.stack_max (call_env args1 ss (push_env envs handler s)).stack_max := by
  exact Aux.M12PartC.mR_callSt args1 ss envs handler s
/- HOL4: ∀c s1 res s2. evaluate (c,s1) = (res,s2) ⇒ option_le s1.stack_max s2.stack_max -/
theorem evaluate_stack_max_le {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (c,s1) = (res,s2) → backendProps.option_le s1.stack_max s2.stack_max := by
  intro h
  have e := Aux.M12PartC.ev_mR c s1
  rw [h] at e
  exact e
/- HOL4: ∀c s1 res s2. evaluate (c,s1) = (res,s2) ⇒
    case s1.stack_max of NONE => s2.stack_max = NONE | SOME stack_max =>
      the stack_max s2.stack_max ≥ stack_max -/
theorem evaluate_stack_max {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (c,s1) = (res,s2) →
      match s1.stack_max with
      | none => s2.stack_max = none
      | some n => misc.the n s2.stack_max ≥ n := by
  intro h
  have e := evaluate_stack_max_le c s1 s2 res h
  cases h1 : s1.stack_max <;> cases h2 : s2.stack_max <;>
    simp_all [backendProps.option_le, misc.the]
/- HOL4: ∀c s1 res s2. evaluate (c,s1) = (res,s2) ∧ IS_SOME s2.stack_max ⇒ IS_SOME s1.stack_max -/
theorem evaluate_stack_max_IS_SOME {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (c,s1) = (res,s2) ∧ s2.stack_max.isSome → s1.stack_max.isSome := by
  rintro ⟨h, hs⟩
  have e := evaluate_stack_max_le c s1 s2 res h
  cases h1 : s1.stack_max <;> cases h2 : s2.stack_max <;>
    simp_all [backendProps.option_le]
/- HOL4: ∀c s1 res s2. evaluate (c,s1) = (res,s2) ⇒ s2.stack_limit = s1.stack_limit -/
theorem evaluate_stack_limit {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (c,s1) = (res,s2) → s2.stack_limit = s1.stack_limit := by
  intro h
  exact (evaluate_consts c s1 s2 res h).2.2.2.2.2.2.2.symm
/- HOL4: ∀c s1 res s2. evaluate (c,s1) = (res,s2) ∧ the s1.stack_limit s1.stack_max ≥
    s1.stack_limit ⇒ the s2.stack_limit s2.stack_max ≥ s2.stack_limit -/
theorem evaluate_stack_limit_stack_max_eq {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (c,s1) = (res,s2) ∧ misc.the s1.stack_limit s1.stack_max ≥ s1.stack_limit →
      misc.the s2.stack_limit s2.stack_max ≥ s2.stack_limit := by
  rintro ⟨h, hs⟩
  have e := evaluate_stack_max_le c s1 s2 res h
  have l := evaluate_stack_limit c s1 s2 res h
  rw [l]
  cases h1 : s1.stack_max <;> cases h2 : s2.stack_max <;>
    simp_all [backendProps.option_le, misc.the]
  omega
/- HOL4: ∀c s1 res s2. evaluate (c,s1) = (res,s2) ∧ the (s1.stack_limit + 1)
    s1.stack_max > s1.stack_limit ⇒ the (s2.stack_limit + 1) s2.stack_max > s2.stack_limit -/
theorem evaluate_stack_limit_stack_max {α C F : Type} [Nonempty C] [Nonempty F]
    (c : wordLang.prog) (s1 s2 : state α C F) (res : Option (result α)) :
    evaluate (c,s1) = (res,s2) ∧ misc.the (s1.stack_limit + 1) s1.stack_max > s1.stack_limit →
      misc.the (s2.stack_limit + 1) s2.stack_max > s2.stack_limit := by
  rintro ⟨h, hs⟩
  have e := evaluate_stack_max_le c s1 s2 res h
  have l := evaluate_stack_limit c s1 s2 res h
  rw [l]
  cases h1 : s1.stack_max <;> cases h2 : s2.stack_max <;>
    simp_all [backendProps.option_le, misc.the]
  omega
/- HOL4: ∀t. inc_clock 0 t = t -/
theorem inc_clock_0 {α C F : Type} [Nonempty C] [Nonempty F] (t : state α C F) : inc_clock 0 t = t := by
  simp [inc_clock]
/- HOL4: ∀t. inc_clock n (inc_clock m t) = inc_clock (n + m) t -/
theorem inc_clock_inc_clock {α C F : Type} [Nonempty C] [Nonempty F] (n m : Nat) (t : state α C F) : inc_clock n (inc_clock m t) = inc_clock (n + m) t := by
  simp [inc_clock, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
/- HOL4: ∀p args sz env handler s res t ck. evaluate (p,call_env args sz
    (push_env env handler (dec_clock (s with clock := ck)))) = (res,t) ⇒
    option_le (call_env args sz (push_env env handler s)).stack_max t.stack_max -/
theorem evaluate_call_push_dec_option_le_stack_max {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (args : List (word_loc α)) (sz : Option Nat)
    (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s t : state α C F)
    (res : Option (result α)) (ck : Nat) :
    evaluate (p,call_env args sz (push_env env handler (dec_clock {s with clock := ck}))) = (res,t) →
      backendProps.option_le (call_env args sz (push_env env handler s)).stack_max t.stack_max := by
  intro h
  have e := evaluate_stack_max_le p _ t res h
  exact e
/- HOL4: ∀p s r t ck r' t'. evaluate (p,s) = (r,t) ∧ evaluate (p,inc_clock ck s) =
    (r',t') ⇒ option_le t.stack_max t'.stack_max -/
theorem evaluate_stack_max_only_grows {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s t t' : state α C F) (r r' : Option (result α)) (ck : Nat) :
    evaluate (p,s) = (r,t) ∧ evaluate (p,inc_clock ck s) = (r',t') →
      backendProps.option_le t.stack_max t'.stack_max := by
  rintro ⟨h, h'⟩
  have e := Aux.M12PartC.ev_shift_max p s ck
  rw [h, show Aux.M12PartC.sh ck 0 s = inc_clock ck s from rfl, h'] at e
  exact e
/- HOL4: ∀p s r t. evaluate (p,s) = (r,t) ⇒ subspt s.code t.code -/
theorem evaluate_code_only_grows {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s t : state α C F) (r : Option (result α)) :
    evaluate (p,s) = (r,t) → sptree.subspt s.code t.code := by
  intro h
  have H := Aux.M12PartC.code_grows p s
  rw [h] at H
  exact Aux.M12PartC.subspt_of _ _ H
/- HOL4: code_ptr_eq_free ns code ∧ subspt code code' ⇒ code_ptr_eq_free ns code' -/
theorem code_ptr_eq_free_subspt (ns : HOL.set Nat)
    (code code' : HOL.num_map (Nat × wordLang.prog × metadata)) :
    code_ptr_eq_free ns code ∧ sptree.subspt code code' → code_ptr_eq_free ns code' := by
  rintro ⟨h, hs⟩ n hn
  obtain ⟨a, p, md, h1, h2⟩ := h n hn
  exact ⟨a, p, md, Aux.subspt_lookup _ _ _ _ hs h1, h2⟩
/- HOL4: code_ptr_eq_free ns code ∧ n ∈ ns ∧ find_code ... ⇒ ptr_eq_free ns expr -/
theorem ptr_eq_free_find_code {α β : Type} (ns : HOL.set Nat)
    (code : HOL.num_map (Nat × wordLang.prog × metadata)) (n : Nat)
    (args : List (word_loc α)) (lsize : HOL.num_map β) (args1 : List (word_loc α))
    (expr : wordLang.prog) (ps : Option β) :
    code_ptr_eq_free ns code ∧ ns n ∧ find_code (some n) args code lsize = some (args1,expr,ps) →
      ptr_eq_free ns expr := by
  rintro ⟨h, hn, hf⟩
  obtain ⟨a, md, h1⟩ := Aux.M12PartC.fc_some hf
  obtain ⟨a', q, md', h2, h3⟩ := h n hn
  rw [h1] at h2
  cases h2
  exact h3
/- HOL4: ∀p s r s'. evaluate ... ∧ ptr_eq_free ns p ∧ code_ptr_eq_free ns s.code ⇒
    s'.ptr_eq_oracle = s.ptr_eq_oracle -/
theorem evaluate_ptr_eq_free {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s s' : state α C F) (r : Option (result α)) (ns : HOL.set Nat) :
    evaluate (p,s) = (r,s') ∧ ptr_eq_free ns p ∧ code_ptr_eq_free ns s.code →
      s'.ptr_eq_oracle = s.ptr_eq_oracle := by
  rintro ⟨h, h1, h2⟩
  have H := (Aux.M12PartC.ptr_free_all ns p s h1 h2).1
  rw [h] at H
  exact H
/- HOL4: ∀p s t. evaluate (p,s) = (NONE,t) ⇒ stack_size t.stack = stack_size s.stack -/
theorem evaluate_NONE_stack_size_const {α C F : Type} [Nonempty C] [Nonempty F]
    (p : wordLang.prog) (s t : state α C F) :
    evaluate (p,s) = (none,t) → stack_size t.stack = stack_size s.stack := by
  intro h
  have h' : evaluate (p,{s with stack := s.stack}) = (none,t) := h
  have H := (Aux.M12PartC.Sw_nrm (Aux.M12PartC.SW_all p s) (by rw [h']; trivial)).1
  rw [h'] at H
  exact (Aux.M12PartC.kS_size H).symm
/- HOL4: env_to_list y f = (q,r) ⇒ (∀n. ALOOKUP q n = lookup n y) ∧
    ∀x1 x2. MEM (x1,x2) q ⇒ lookup x1 y = SOME x2 -/
theorem env_to_list_lookup_equiv {α : Type} (y : HOL.num_map (word_loc α))
    (f : Nat → Nat → Nat) (q : List (Nat × word_loc α)) (r : Nat → Nat → Nat) :
    env_to_list y f = (q,r) →
      (∀ n, HOL.ALOOKUP q n = sptree.lookup n y) ∧
      ∀ x1 x2, (x1,x2) ∈ q → sptree.lookup x1 y = some x2 := by
  intro h
  have e : q = (env_to_list y f).1 := by rw [h]
  subst e
  refine ⟨Aux.M12PartC.e2l_lookup y f, fun x1 x2 hx => ?_⟩
  rw [← Aux.M12PartC.e2l_lookup y f]
  exact (Aux.M12PartC.alookup_mem (Aux.M12PartC.e2l_nodup y f) x1 x2).2 hx
/- HOL4: env_to_list y perm = (vs,other) ⇒ ALL_DISTINCT (MAP FST vs) -/
theorem env_to_list_ALL_DISTINCT {α : Type} (y : HOL.num_map (word_loc α))
    (perm : Nat → Nat → Nat) (vs : List (Nat × word_loc α))
    (other : Nat → Nat → Nat) :
    env_to_list y perm = (vs,other) → HOL.ALL_DISTINCT (vs.map Prod.fst) := by
  intro h
  have e : vs = (env_to_list y perm).1 := by rw [h]
  subst e
  exact (Aux.ALL_DISTINCT_iff _).2 (Aux.M12PartC.e2l_nodup y perm)
/- HOL4: ALL_DISTINCT (MAP FST (FST (env_to_list y perm))) -/
theorem env_to_list_ALL_DISTINCT_FST {α : Type} (y : HOL.num_map (word_loc α))
    (perm : Nat → Nat → Nat) :
    HOL.ALL_DISTINCT ((env_to_list y perm).1.map Prod.fst) := by
  exact (Aux.ALL_DISTINCT_iff _).2 (Aux.M12PartC.e2l_nodup y perm)
/- HOL4: ∀code dest args lsize args1 expr ps. find_code ... ∧ no_alloc_code code ⇒ no_alloc expr -/
theorem no_alloc_find_code {α β : Type}
    (code : HOL.num_map (Nat × wordLang.prog × metadata)) (dest : Option Nat)
    (args : List (word_loc α)) (lsize : HOL.num_map β) (args1 : List (word_loc α))
    (expr : wordLang.prog) (ps : Option β) :
    find_code dest args code lsize = some (args1,expr,ps) ∧ no_alloc_code code → no_alloc expr := by
  rintro ⟨hf, h⟩
  obtain ⟨k, a, md, h1⟩ := Aux.M12PartC.fc_lookup hf
  exact h k a expr md h1
/- HOL4: ∀code dest args lsize args1 expr ps. no_install_code code ∧ find_code ... ⇒ no_install expr -/
theorem no_install_find_code {α β : Type}
    (code : HOL.num_map (Nat × wordLang.prog × metadata)) (dest : Option Nat)
    (args : List (word_loc α)) (lsize : HOL.num_map β) (args1 : List (word_loc α))
    (expr : wordLang.prog) (ps : Option β) :
    no_install_code code ∧ find_code dest args code lsize = some (args1,expr,ps) → no_install expr := by
  rintro ⟨h, hf⟩
  obtain ⟨k, a, md, h1⟩ := Aux.M12PartC.fc_lookup hf
  exact h k a expr md h1
/- HOL4: ∀prog s result s1. evaluate ... ∧ no_install prog ∧ no_install_code s.code ⇒ s.code = s1.code -/
theorem no_install_evaluate_const_code {α C F : Type} [Nonempty C] [Nonempty F]
    (prog : wordLang.prog) (s s1 : state α C F) (result : Option (result α)) :
    evaluate (prog,s) = (result,s1) ∧ no_install prog ∧ no_install_code s.code → s.code = s1.code := by
  rintro ⟨h, h1, h2⟩
  have H := Aux.M12PartC.no_install_all prog s h1 h2
  rw [h] at H
  exact H.symm
/- HOL4: ∀p x. x ∈ word_get_code_labels p ⇔ ¬not_created_subprogs ... p -/
theorem get_code_labels_not_created (p : wordLang.prog) (x : Nat) :
    x ∈ word_get_code_labels p ↔ ¬not_created_subprogs
      (fun sp => sp ≠ .Call none (some x) [] none ∧ sp ≠ .LocValue 0 x) p := by
  exact Aux.M12PartC.labels_not_created x p
/- HOL4: ∀code dest args lsize args1 expr ps. find_code ... ∧ no_mt_code code ⇒ no_mt expr -/
theorem no_mt_find_code {α β : Type}
    (code : HOL.num_map (Nat × wordLang.prog × metadata)) (dest : Option Nat)
    (args : List (word_loc α)) (lsize : HOL.num_map β) (args1 : List (word_loc α))
    (expr : wordLang.prog) (ps : Option β) :
    find_code dest args code lsize = some (args1,expr,ps) ∧ no_mt_code code → no_mt expr := by
  rintro ⟨hf, h⟩
  obtain ⟨k, a, md, h1⟩ := Aux.M12PartC.fc_lookup hf
  exact h k a expr md h1
/- HOL4: ∀l1 l2. PERM l1 l2 ∧ ALL_DISTINCT (MAP FST l1) ⇒ fromAList l1 = fromAList l2 -/
theorem PERM_fromAList {α : Type} (l1 l2 : List (Nat × α)) :
    HOL.PERM l1 l2 ∧ HOL.ALL_DISTINCT (l1.map Prod.fst) →
      sptree.fromAList l1 = sptree.fromAList l2 := by
  rintro ⟨h1, h2⟩
  exact Aux.M12PartC.fromAList_perm ((Aux.PERM_iff _ _).1 h1) ((Aux.ALL_DISTINCT_iff _).1 h2)
/- HOL4: ∀l1 l2. LIST_REL PERM_STACK l1 l2 ⇒ stack_size l1 = stack_size l2 -/
theorem stack_size_perm {α : Type} (l1 l2 : List (stack_frame α)) :
    HOL.LIST_REL (fun s1 s2 => PERM_STACK s1 s2) l1 l2 → stack_size l1 = stack_size l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => intro h; rfl
      | cons b bs => intro h; simp [HOL.LIST_REL] at h
  | cons a as ih =>
      cases l2 with
      | nil => intro h; simp [HOL.LIST_REL] at h
      | cons b bs =>
          intro h
          have hab := h.1
          have htail := h.2
          have hframe : stack_size_frame a = stack_size_frame b := by
            cases a <;> cases b <;> simp [PERM_STACK, stack_size_frame] at hab ⊢ <;>
              split <;> simp_all [stack_size_frame]
          rw [Aux.M12PartC.stack_cons, Aux.M12PartC.stack_cons, hframe, ih bs htail]
/- HOL4: PERM (FST (env_to_list env perm)) (FST (env_to_list env perm')) -/
theorem env_to_list_PERM {α : Type} (env : HOL.num_map (word_loc α))
    (perm perm' : Nat → Nat → Nat) :
    HOL.PERM (env_to_list env perm).1 (env_to_list env perm').1 := by
  exact (Aux.PERM_iff _ _).2
    ((Aux.M12PartC.e2l_perm env perm).trans (Aux.M12PartC.e2l_perm env perm').symm)
/- HOL4: ∀prog st perm stack. ... -/
theorem permute_swap_lemma2 {α C F : Type} [Nonempty C] [Nonempty F]
    (prog : wordLang.prog) (st : state α C F) (perm : Nat → Nat → Nat)
    (stack : List (stack_frame α)) :
    (let (res,rst) := evaluate (prog,st)
     res ≠ some .Error ∧ no_alloc_code st.code ∧ no_alloc prog ∧
       no_install_code st.code ∧ no_install prog ∧
       HOL.LIST_REL (fun s1 s2 => PERM_STACK s1 s2) stack st.stack →
       ∃ perm' stack', evaluate (prog,{st with permute := perm, stack := stack}) =
         (res,{rst with permute := perm', stack := stack'}) ∧
         HOL.LIST_REL (fun s1 s2 => PERM_STACK s1 s2) stack' rst.stack) :=
  fun ⟨h, h1, h2, h3, h4, h5⟩ =>
    (Aux.M12PartC.PO2_all prog st ⟨h2, h4⟩ (fun k n q md hk => ⟨h1 k n q md hk, h3 k n q md hk⟩) perm stack h5).elim
      (fun e => (h e).elim) (fun H => H)
/- HOL4: ∀prog st perm stack. ... -/
theorem permute_swap_lemma3 {α C F : Type} [Nonempty C] [Nonempty F]
    (prog : wordLang.prog) (st : state α C F) (perm : Nat → Nat → Nat)
    (stack : List (stack_frame α)) :
    (let (res,rst) := evaluate (prog,st)
     res ≠ some .Error ∧ no_alloc_code st.code ∧ no_alloc prog ∧
       no_install_code st.code ∧ no_install prog ∧
       (∀ sf ∈ st.stack, (match sf with | .StackFrame _ _ vs _ => HOL.ALL_DISTINCT (vs.map Prod.fst))) →
       ∃ perm' stack', evaluate (prog,{st with permute := perm}) =
         (res,{rst with permute := perm', stack := stack'}) ∧
         HOL.LIST_REL (fun s1 s2 => PERM_STACK s1 s2) stack' rst.stack) := by
  have hr : ∀ l : List (stack_frame α),
      (∀ sf ∈ l, (match sf with | .StackFrame _ _ vs _ => HOL.ALL_DISTINCT (vs.map Prod.fst))) →
      HOL.LIST_REL (fun s1 s2 => PERM_STACK s1 s2) l l := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons f l ih =>
      intro h
      refine ⟨?_, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
      have h1 := h f (List.mem_cons_self ..)
      obtain ⟨m, e0, e, o⟩ := f
      exact ⟨rfl, rfl, rfl, (Aux.PERM_iff _ _).2 (List.Perm.refl _), h1⟩
  exact fun ⟨h, h1, h2, h3, h4, h5⟩ =>
    permute_swap_lemma2 prog st perm st.stack ⟨h, h1, h2, h3, h4, hr _ h5⟩
end wordProps
