import CakeML.Aux.M12PartA.ColourFrame

/-! Colouring of calls that return into the caller. -/

set_option pp.maxSteps 60
set_option linter.unusedSimpArgs false
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc wordProps

variable {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
  {lt : List (HOL.num_set × HOL.num_set)} {bits : Nat}

/-- What the caller does with the result of the callee. -/
def afterCall (U : HOL.set Nat) (ns : List Nat) (h : Option (Nat × wordLang.prog × Nat × Nat))
    (rh : wordLang.prog) (l1 l2 : Nat) (q : Option (result α) × state α C F) :
    Option (result α) × state α C F :=
  match q with
  | (some (.Result v ys),s2) =>
      if v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length then (some .Error,s2) else
      match pop_env s2 with
      | none => (some .Error,s2)
      | some s1 =>
          if sptree.domain s1.locals = U then evaluate (rh,set_vars ns ys s1)
          else (some .Error,s1)
  | (some (.Exception v w),s2) =>
      match h with
      | none => (some (.Exception v w),s2)
      | some (n,p,a,b) =>
          if v ≠ .Loc a b then (some .Error,s2) else
          if sptree.domain s2.locals = U then evaluate (p,set_var n w s2)
          else (some .Error,s2)
  | (none,s1) => (some .Error,s1)
  | (some (.Break _),s1) => (some .Error,s1)
  | (some (.Continue _),s1) => (some .Error,s1)
  | (some .TimeOut,s1) => (some .TimeOut,s1)
  | (some .NotEnoughSpace,s1) => (some .NotEnoughSpace,s1)
  | (some (.FinalFFI e),s1) => (some (.FinalFFI e),s1)
  | (some .Error,s1) => (some .Error,s1)

theorem call_some {s : state α C F} {ns : List Nat} {c : cutsets} {rh : wordLang.prog} {l1 l2 : Nat}
    {dest : Option Nat} {args : List Nat} {h : Option (Nat × wordLang.prog × Nat × Nat)}
    {xs args1 : List (word_loc α)} {callee : wordLang.prog} {ss : Option Nat}
    {envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)}
    (h1 : get_vars args s = some xs) (h2 : ¬ bad_dest_args dest args)
    (h3 : find_code dest (add_ret_loc (some (ns,c,rh,l1,l2)) xs) s.code s.stack_size =
      some (args1,callee,ss))
    (h4 : ¬ (sptree.domain c.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns))
    (h5 : cut_envs c s.locals = some envs) (h6 : ¬ s.clock = 0) :
    evaluate (.Call (some (ns,c,rh,l1,l2)) dest args h,s) =
      afterCall (HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)) ns h rh l1 l2
        (fix_clock (call_env args1 ss (push_env envs h (dec_clock s)))
          (evaluate (callee,call_env args1 ss (push_env envs h (dec_clock s))))) := by
  rw [evaluate]
  simp only [h1,h2,if_false,h3,h4,h5]
  rw [if_neg h6]
  generalize fix_clock (call_env args1 ss (push_env envs h (dec_clock s)))
          (evaluate (callee,call_env args1 ss (push_env envs h (dec_clock s)))) = q
  obtain ⟨r,s2⟩ := q
  cases r with
  | none => rfl
  | some r =>
      cases r with
      | Result v ys =>
          simp only [afterCall]
          by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
          · rw [if_pos hv,if_pos hv]
          · rw [if_neg hv,if_neg hv]
            cases pop_env s2 <;> rfl
      | Exception v w => cases h <;> rfl
      | _ => rfl

theorem stack_size_frames (n : Option Nat) (a b a' b' : List (Nat × word_loc α))
    (o : Option (Nat × Nat × Nat)) (st : List (stack_frame α)) :
    stack_size (.StackFrame n a b o :: st) = stack_size (.StackFrame n a' b' o :: st) := by
  cases o <;> rfl

theorem pop_frame {s : state α C F} {n : Option Nat} {x : HOL.num_map (word_loc α)}
    {l : List (Nat × word_loc α)} {o : Option (Nat × Nat × Nat)} {rest : List (stack_frame α)}
    (h : s.stack = .StackFrame n (sptree.toAList x) l o :: rest) :
    pop_env s = some {s with locals := restored l x, stack := rest, locals_size := n, handler := (o.map Prod.fst).getD s.handler} := by
  cases o with
  | none => simp only [pop_env,h,restored]; rfl
  | some q => obtain ⟨a,b,c⟩ := q; simp only [pop_env,h,restored]; rfl

theorem lastn_full {β : Type} (x : β) (xs : List β) : HOL.LASTN (xs.length + 1) (x :: xs) = x :: xs := by
  simp only [HOL.LASTN]
  rw [List.take_of_length_le (by simp)]
  simp

theorem lastn_cons {β : Type} {k : Nat} (x : β) {xs : List β} (h : k ≤ xs.length) :
    HOL.LASTN k (x :: xs) = HOL.LASTN k xs := by
  simp only [HOL.LASTN,List.reverse_cons]
  rw [List.take_append_of_le_length (by simpa using h)]

theorem inserted_rel {ns : List Nat} {ys : List (word_loc α)} (hl : ns.length = ys.length)
    {s t : HOL.num_map (word_loc α)}
    (hi : Inj f (fun k => k ∈ ns ∨ sptree.domain s k)) (hr : Rel f All s t) :
    Rel f All (sptree.alist_insert ns ys s) (sptree.alist_insert (ns.map f) ys t) := by
  have h1 : Rel f (fun k => k ∈ ns ∨ sptree.domain s k)
      (sptree.alist_insert ns ys s) (sptree.alist_insert (ns.map f) ys t) :=
    rel_sets hi hl (fun _ h => h) (fun _ h => Or.inl h) hr.to
  refine h1.all ?_
  clear h1 hi hr
  induction ns generalizing ys with
  | nil => intro k hk; exact Or.inr hk
  | cons a ns ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
          intro k hk
          simp only [sptree.alist_insert,domI] at hk
          rcases hk with rfl | hk
          · exact Or.inl (by simp)
          · rcases ih (by simpa using hl) k hk with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr h

theorem inserted_one {n : Nat} (v : word_loc α) {s t : HOL.num_map (word_loc α)}
    (hi : Inj f (fun k => k = n ∨ sptree.domain s k)) (hr : Rel f All s t) :
    Rel f All (sptree.insert n v s) (sptree.insert (f n) v t) := by
  have h1 : Rel f (fun k => k = n ∨ sptree.domain s k)
      (sptree.insert n v s) (sptree.insert (f n) v t) :=
    rel_set hi (fun _ h => h) (Or.inl rfl) v hr.to
  exact h1.all (fun k hk => (domI _ _ _ _).mp hk)

/-- The handler of the coloured call. -/
def colH (f : Nat → Nat) (h : Option (Nat × wordLang.prog × Nat × Nat)) :
    Option (Nat × wordLang.prog × Nat × Nat) :=
  h.map fun (v,p,l1,l2) => (f v,apply_colour f p,l1,l2)

theorem call_core {c0 : state α C F} {n0 : Option Nat} {x1 y1 : HOL.num_map (word_loc α)}
    {e : List (Nat × word_loc α)} {o : Option (Nat × Nat × Nat)} {st0 : List (stack_frame α)}
    {U U' : HOL.set Nat} {ns : List Nat} {h : Option (Nat × wordLang.prog × Nat × Nat)}
    {rh rh' callee : wordLang.prog} {l1 l2 cl td : Nat}
    (hst : c0.stack = .StackFrame n0 (sptree.toAList x1) e o :: st0)
    (hU : ∀ k, U k ↔ k ∈ e.map Prod.fst ∨ sptree.domain x1 k)
    (hU' : ∀ k, U' k ↔ k ∈ (e.map (mk f)).map Prod.fst ∨ sptree.domain y1 k)
    (hin : Inj f (fun k => k ∈ ns ∨ U k)) (hrel : Rel f All x1 y1)
    (hr : ∀ (st : state α C F) L P, Rel f All st.locals L → Sim f live lt rh rh' st L P)
    (hh : ∀ v p a b, h = some (v,p,a,b) → Inj f (fun k => k = v ∨ U k) ∧
      ∀ (st : state α C F) L P, Rel f All st.locals L → Sim f live lt p (apply_colour f p) st L P)
    (ho : match h with
      | none => o = none
      | some (_,_,a,b) => c0.handler = st0.length ∧ ∃ h0, o = some (h0,a,b)) :
    ∃ R res rst,
      afterCall U ns h rh l1 l2 (let q := evaluate (callee,{c0 with permute := R})
        (q.1,{q.2 with clock := min cl q.2.clock, termdep := td})) = (res,rst) ∧
      (res = some .Error ∨ ∃ L' P',
        afterCall U' (ns.map f) (colH f h) rh' l1 l2 (let q := evaluate (callee,{c0 with
            stack := .StackFrame n0 (sptree.toAList y1) (e.map (mk f)) o :: st0})
          (q.1,{q.2 with clock := min cl q.2.clock, termdep := td})) =
          (res,{rst with locals := L', permute := P'}) ∧
        Exit f live lt res rst.locals L') := by
  letI : Nonempty C := ⟨(c0.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨c0.ffi.ffi_state⟩
  have hval : s_val_eq c0.stack
      (.StackFrame n0 (sptree.toAList y1) (e.map (mk f)) o :: st0) := by
    rw [hst]; exact ⟨⟨(mk_vals e).symm,rfl,rfl⟩,val_refl _⟩
  have hiU : Inj f (fun k => k ∈ e.map Prod.fst ∨ sptree.domain x1 k) := fun a b ha hb =>
    hin a b (Or.inr ((hU a).mpr ha)) (Or.inr ((hU b).mpr hb))
  have hsw := evaluate_stack_swap callee c0
  obtain ⟨res,s2,he⟩ : ∃ res s2, evaluate (callee,c0) = (res,s2) := ⟨_,_,rfl⟩
  have hep : evaluate (callee,{c0 with permute := c0.permute}) = (res,s2) := he
  rw [he] at hsw
  have domS : ∀ l : List (Nat × word_loc α), l.map Prod.fst = e.map Prod.fst →
      sptree.domain (restored l x1) = U := by
    intro l hl; funext k; apply propext; rw [restored_dom,hl,hU]
  have domT : ∀ l : List (Nat × word_loc α), l.map Prod.fst = e.map Prod.fst →
      sptree.domain (restored (l.map (mk f)) y1) = U' := by
    intro l hl; funext k; apply propext; rw [restored_dom,mk_keys,hl,← mk_keys,hU']
  have relR : ∀ l : List (Nat × word_loc α), l.map Prod.fst = e.map Prod.fst →
      Rel f All (restored l x1) (restored (l.map (mk f)) y1) := by
    intro l hl; exact restored_rel (by rw [hl]; exact hiU) hrel
  cases res with
  | none => exact ⟨c0.permute,_,_,rfl,Or.inl (by rw [hep] <;> rfl)⟩
  | some r =>
  cases r with
  | Error => exact ⟨c0.permute,_,_,rfl,Or.inl (by rw [hep] <;> rfl)⟩
  | Break k => exact ⟨c0.permute,_,_,rfl,Or.inl (by rw [hep] <;> rfl)⟩
  | Continue k => exact ⟨c0.permute,_,_,rfl,Or.inl (by rw [hep] <;> rfl)⟩
  | TimeOut =>
      have he' := hsw.2.2 _ hval
      exact ⟨c0.permute,_,{s2 with clock := min cl s2.clock, termdep := td},by rw [hep] <;> rfl,
        Or.inr ⟨s2.locals,s2.permute,by rw [he'] <;> rfl,exit_same (by intro h; exact h)⟩⟩
  | NotEnoughSpace =>
      have he' := hsw.2.2 _ hval
      exact ⟨c0.permute,_,{s2 with clock := min cl s2.clock, termdep := td},by rw [hep] <;> rfl,
        Or.inr ⟨s2.locals,s2.permute,by rw [he'] <;> rfl,exit_same (by intro h; exact h)⟩⟩
  | FinalFFI e =>
      have he' := hsw.2.2 _ hval
      exact ⟨c0.permute,_,{s2 with clock := min cl s2.clock, termdep := td},by rw [hep] <;> rfl,
        Or.inr ⟨s2.locals,s2.permute,by rw [he'] <;> rfl,exit_same (by intro h; exact h)⟩⟩
  | Result v ys =>
      obtain ⟨hk,_,hx⟩ := hsw
      obtain ⟨z,he',hv,hkz⟩ := hx _ hval
      by_cases hc : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · refine ⟨c0.permute,_,_,rfl,Or.inl ?_⟩
        rw [hep]; simp only [afterCall]; rw [if_pos hc]
      have hc' : ¬ (v ≠ .Loc l1 l2 ∨ ys.length ≠ (ns.map f).length) := by
        simpa only [List.length_map] using hc
      have hlen : ns.length = ys.length := by
        rw [not_or] at hc; exact (Decidable.not_not.mp hc.2).symm
      rw [hst] at hk
      obtain ⟨l,rest,hs2,rfl,hl⟩ := frames_back hk hkz hv
      obtain ⟨perm2,res,rst,he2,hx2⟩ := hr
        {s2 with locals := sptree.alist_insert ns ys (restored l x1), stack := rest, locals_size := n0, handler := (o.map Prod.fst).getD s2.handler, clock := min cl s2.clock, termdep := td}
        (sptree.alist_insert (ns.map f) ys (restored (l.map (mk f)) y1)) s2.permute
        (inserted_rel hlen (by rw [domS l hl]; exact hin) (relR l hl))
      obtain ⟨R,heR⟩ := eval_swap he (by simp) perm2
      refine ⟨R,res,rst,?_,?_⟩
      · rw [heR]
        simp only [afterCall]
        rw [if_neg hc]
        rw [pop_frame (s := {s2 with permute := perm2, clock := min cl s2.clock, termdep := td}) hs2]
        simp only [domS l hl,if_true]
        exact he2
      · rcases hx2 with hx2 | ⟨L2,P2,he2',hx2⟩
        · exact Or.inl hx2
        · refine Or.inr ⟨L2,P2,?_,hx2⟩
          rw [he']
          simp only [afterCall]
          rw [if_neg hc']
          rw [pop_frame (s := {s2 with stack := .StackFrame n0 (sptree.toAList y1) (l.map (mk f)) o :: rest, clock := min cl s2.clock, termdep := td}) rfl]
          simp only [domT l hl,if_true]
          exact he2'
  | Exception v w =>
      obtain ⟨hlt,e0,e1,n',ls,m,lss,hlast,_,⟨hks,hloc⟩,hkls,hhn,hx⟩ := hsw
      cases h with
      | none =>
          subst ho
          have hle : c0.handler + 1 ≤ st0.length := by
            rw [hst] at hlt
            simp only [List.length_cons] at hlt
            by_cases hq : c0.handler = st0.length
            · rw [hst,hq,lastn_full] at hlast
              simp at hlast
            · omega
          rw [hst,lastn_cons _ hle] at hlast
          obtain ⟨z,locs,he',⟨lss',hk',hloc',hvs⟩,hvz,hkz⟩ := hx
            (.StackFrame n0 (sptree.toAList y1) (e.map (mk f)) none :: st0) e0 e1 ls
            ⟨by rw [lastn_cons _ hle]; exact hlast,hval⟩
          have hlss : lss' = lss := pair_ext (hk'.symm.trans hks) hvs.symm
          have hz : z = s2.stack := stack_ext3 (key_symm hkls) hkz hvz
          subst hlss hz
          rw [← hhn,hloc',← hloc] at he'
          exact ⟨c0.permute,_,{s2 with clock := min cl s2.clock, termdep := td},by rw [hep] <;> rfl,
            Or.inr ⟨s2.locals,s2.permute,by rw [he'] <;> rfl,exit_same (by intro h; exact h)⟩⟩
      | some q =>
          obtain ⟨hv,p,a,b⟩ := q
          obtain ⟨hhl,h0,rfl⟩ := ho
          obtain ⟨hinj,hsim⟩ := hh hv p a b rfl
          rw [hst,hhl,lastn_full] at hlast
          simp only [List.cons.injEq,stack_frame.StackFrame.injEq,Option.some.injEq] at hlast
          obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩ := hlast
          obtain ⟨z,locs,he',⟨lss',hk',hloc',hvs⟩,hvz,hkz⟩ := hx
            (.StackFrame n0 (sptree.toAList y1) (e.map (mk f)) (some (h0,a,b)) :: st0)
            (sptree.toAList y1) (e.map (mk f)) st0 ⟨by rw [hhl,lastn_full],hval⟩
          have hlss : lss' = lss.map (mk f) :=
            pair_ext (by rw [← hk',mk_keys,mk_keys,hks]) (by rw [mk_vals]; exact hvs.symm)
          have hz : z = s2.stack := stack_ext3 (key_symm hkls) hkz hvz
          subst hlss hz
          by_cases hc : v ≠ .Loc a b
          · refine ⟨c0.permute,_,_,rfl,Or.inl ?_⟩
            rw [hep]; simp only [afterCall]; rw [if_pos hc]
          have hloc2 : s2.locals = restored lss x1 := hloc
          have hloc2' : locs = restored (lss.map (mk f)) y1 := hloc'
          subst hloc2'
          obtain ⟨perm2,res,rst,he2,hx2⟩ := hsim
            {s2 with locals := sptree.insert hv w (restored lss x1), clock := min cl s2.clock, termdep := td}
            (sptree.insert (f hv) w (restored (lss.map (mk f)) y1)) s2.permute
            (inserted_one w (by rw [domS lss hks.symm]; exact hinj) (relR lss hks.symm))
          obtain ⟨R,heR⟩ := eval_swap he (by simp) perm2
          refine ⟨R,res,rst,?_,?_⟩
          · rw [heR]
            simp only [afterCall]
            rw [if_neg hc]
            simp only [hloc2,domS lss hks.symm,if_true,set_var]
            exact he2
          · rcases hx2 with hx2 | ⟨L2,P2,he2',hx2⟩
            · exact Or.inl hx2
            · refine Or.inr ⟨L2,P2,?_,hx2⟩
              rw [he']
              simp only [afterCall,colH,Option.map_some]
              rw [if_neg hc]
              simp only [domT lss hks.symm,if_true,set_var]
              simp only [hhn] at he2'
              exact he2'

theorem get_vars_perm (args : List Nat) (st : state α C F) (perm : Nat → Nat → Nat) :
    get_vars args {st with permute := perm} = get_vars args st := by
  induction args with
  | nil => rfl
  | cons a args ih => simp only [get_vars,ih]; rfl

theorem cut_envs_sub {c : cutsets} {t a b : HOL.num_map (word_loc α)}
    (h : cut_envs c t = some (a,b)) {k : Nat} (hk : sptree.domain a k) : sptree.domain c.1 k := by
  simp only [cut_envs,cut_names] at h
  by_cases h1 : HOL.SUBSET (sptree.domain c.1) (sptree.domain t)
  · by_cases h2 : HOL.SUBSET (sptree.domain c.2) (sptree.domain t)
    · simp only [h1,h2,if_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hk
      rw [Aux.lookup_inter] at hv
      cases hc : sptree.lookup k c.1 with
      | none => simp [hc] at hv
      | some u => exact (Aux.domain_iff _ _).mpr ⟨u,hc⟩
    · simp [h1,h2] at h
  · simp [h1] at h

theorem sim_Call (H1 : CutsLemma α) (H2 : PermLemma α) (H3 : KeysLemma α)
    {vs args : List Nat} {c : cutsets} {rh : wordLang.prog} {l1 l2 : Nat} {dest : Option Nat}
    {h : Option (Nat × wordLang.prog × Nat × Nat)}
    {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (ha : HOL.INJ f (sptree.domain (sptree.union (sptree.union c.2 c.1)
      (numset_list_insert args HOL.LN))) HOL.UNIV)
    (hv : HOL.INJ f (sptree.domain (numset_list_insert vs (sptree.union c.2 c.1))) HOL.UNIV)
    (hr : Rel f (sptree.domain (get_live bits (.Call (some (vs,c,rh,l1,l2)) dest args h) live lt))
      st.locals L)
    (ihr : ∀ (st : state α C F) L P, Rel f All st.locals L →
      Sim f live lt rh (apply_colour f rh) st L P)
    (ihh : ∀ v p a b, h = some (v,p,a,b) →
      HOL.INJ f (sptree.domain (sptree.insert v () (sptree.union c.2 c.1))) HOL.UNIV ∧
      ∀ (st : state α C F) L P, Rel f All st.locals L →
        Sim f live lt p (apply_colour f p) st L P) :
    Sim f live lt (.Call (some (vs,c,rh,l1,l2)) dest args h)
      (apply_colour f (.Call (some (vs,c,rh,l1,l2)) dest args h)) st L P := by
  rw [apply_colour_Call]
  simp only [Option.map_some]
  simp only [get_live] at hr
  have hsub : ∀ k, HOL.UNION (sptree.domain c.1) (sptree.domain c.2) k →
      sptree.domain (sptree.union (sptree.union c.1 c.2) (numset_list_insert args HOL.LN)) k := by
    intro k hk; simp only [domU]; exact Or.inl hk
  have hiu : HOL.INJ f (HOL.UNION (sptree.domain c.1) (sptree.domain c.2)) HOL.UNIV :=
    inj_univ (inj_of ha) (by
      intro k hk; simp only [domU]; exact Or.inl hk.symm)
  cases h1 : get_vars args st with
  | none =>
      exact error_left P (by rw [evaluate]; simp only [get_vars_perm,h1])
  | some xs =>
  have h1p : ∀ perm, get_vars args {st with permute := perm} = some xs :=
    fun perm => (get_vars_perm args st perm).trans h1
  have h1' := gvs (s := {st with permute := P}) hr
    (fun k hk => by simp only [domU,domNL]; exact Or.inr (Or.inl hk)) (h1p P)
  by_cases h2 : bad_dest_args dest args
  · exact error_left P (by rw [evaluate]; simp only [h1p,h2,if_true])
  have h2' : ¬ bad_dest_args dest (args.map f) := by
    simpa only [bad_dest_args,List.map_eq_nil_iff] using h2
  cases h3 : find_code dest (add_ret_loc (some (vs,c,rh,l1,l2)) xs) st.code st.stack_size with
  | none => exact error_left P (by rw [evaluate]; simp only [h1p,h2,if_false,h3])
  | some q =>
  obtain ⟨args1,callee,ss⟩ := q
  have h3' : find_code dest (add_ret_loc
      (some (vs.map f,apply_nummaps_key f c,apply_colour f rh,l1,l2)) xs) st.code st.stack_size =
      some (args1,callee,ss) := h3
  by_cases h4 : sptree.domain c.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT vs
  · exact error_left P (by rw [evaluate]; simp only [h1p,h2,if_false,h3]; rw [if_pos h4])
  cases h5 : cut_envs c st.locals with
  | none =>
      exact error_left P (by rw [evaluate]; simp only [h1p,h2,if_false,h3]; rw [if_neg h4]; simp only [h5])
  | some q =>
  obtain ⟨x1,x2⟩ := q
  obtain ⟨y1,y2,e,m,h5',hperm,hy2,hrel,hx1,hek,hx2,hey⟩ :=
    cut_frames H1 H2 H3 hiu h5 (hr.mono hsub) P
  have h4' : ¬ (sptree.domain (apply_nummaps_key f c).1 = HOL.EMPTY ∨
      ¬ HOL.ALL_DISTINCT (vs.map f)) := by
    rw [not_or,Decidable.not_not] at h4 ⊢
    constructor
    · intro he
      apply h4.1
      funext k
      apply propext
      constructor
      · intro hk
        rw [← hx1] at hk
        obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hk
        have := cut_envs_sub h5' ((Aux.domain_iff _ _).mpr ⟨v,hrel k v trivial hv⟩)
        rw [he] at this
        exact this.elim
      · intro hk; exact hk.elim
    · have hd := h4.2
      rw [Aux.ALL_DISTINCT_iff] at hd ⊢
      exact nodup_map_on f _ hd (fun a ha b hb => hv.2 a b
        ((domNL _ _ _).mpr (Or.inl ha)) ((domNL _ _ _).mpr (Or.inl hb)))
  let o : Option (Nat × Nat × Nat) := h.map (fun h => (st.handler,h.2.2.1,h.2.2.2))
  have ho : (colH f h).map (fun h => (st.handler,h.2.2.1,h.2.2.2)) = o := by cases h <;> rfl
  let F1 : List (stack_frame α) := .StackFrame st.locals_size (sptree.toAList x1) e o :: st.stack
  let F2 : List (stack_frame α) :=
    .StackFrame st.locals_size (sptree.toAList y1) (e.map (mk f)) o :: st.stack
  have hF : stack_size F2 = stack_size F1 := stack_size_frames _ _ _ _ _ _ _
  let SM : Option Nat := HOL.OPTION_MAP2 max (HOL.OPTION_MAP2 max st.stack_max (stack_size F1))
    (HOL.OPTION_MAP2 (· + ·) (stack_size F1) ss)
  by_cases h6 : st.clock = 0
  · obtain ⟨perm,hp⟩ := hperm m
    refine ⟨perm,some .TimeOut,flush_state True {st with stack := [], stack_max := SM, permute := perm},
      ?_,Or.inr ⟨HOL.LN,P,?_,?_⟩⟩
    · rw [evaluate]
      simp only [h1p,h2,if_false,h3]
      rw [if_neg h4]
      simp only [h5]
      rw [if_pos h6]
      simp only [call_env,push_env,hp,flush_state,if_true]
      rfl
    · rw [evaluate]
      simp only [h1',h2',if_false,h3']
      rw [if_neg h4']
      simp only [h5']
      rw [if_pos h6]
      have ho' := ho
      simp only [colH] at ho'
      simp only [call_env,push_env,hy2,flush_state,if_true,ho']
      rw [show stack_size (.StackFrame st.locals_size (sptree.toAList y1) (e.map (mk f)) o :: st.stack) = stack_size F1 from hF]
    · simp only [flush_state,if_true]; exact rfl
  let c0 : state α C F := {st with
    locals := misc.fromList2 args1, locals_size := ss, stack := F1, stack_max := SM, permute := m,
    handler := (match h with | none => st.handler | some _ => st.stack.length),
    clock := st.clock - 1}
  have hS : ∀ perm R, env_to_list x2 perm = (e,R) →
      call_env args1 ss (push_env (x1,x2) h (dec_clock {st with permute := perm})) =
        {c0 with permute := R} := by
    intro perm R hp
    simp only [call_env,push_env,dec_clock,hp]
    rfl
  have hT : call_env args1 ss (push_env (y1,y2) (colH f h)
      (dec_clock {st with locals := L, permute := P})) = {c0 with stack := F2} := by
    simp only [call_env,push_env,dec_clock,hy2,ho]
    rw [show stack_size (.StackFrame st.locals_size (sptree.toAList y1) (e.map (mk f)) o :: st.stack) = stack_size F1 from hF]
    cases h <;> rfl
  have hU : ∀ k, HOL.UNION (sptree.domain x1) (sptree.domain x2) k ↔
      k ∈ e.map Prod.fst ∨ sptree.domain x1 k := by
    intro k; rw [hek,← hx2]; exact Or.comm
  have hU' : ∀ k, HOL.UNION (sptree.domain y1) (sptree.domain y2) k ↔
      k ∈ (e.map (mk f)).map Prod.fst ∨ sptree.domain y1 k := by
    intro k; rw [hey]; exact Or.comm
  have hall : ∀ k, HOL.UNION (sptree.domain x1) (sptree.domain x2) k →
      sptree.domain (sptree.union c.2 c.1) k := by
    intro k hk; rw [hx1,hx2] at hk; rw [domU]; exact hk.symm
  obtain ⟨R,res,rst,hcs,hct⟩ := call_core (c0 := c0) (callee := callee) (l1 := l1) (l2 := l2)
    (cl := st.clock - 1) (td := st.termdep) (ns := vs) (h := h) rfl hU hU'
    (fun a b ha hb => hv.2 a b
      ((domNL _ _ _).mpr (ha.imp id (hall a))) ((domNL _ _ _).mpr (hb.imp id (hall b))))
    hrel ihr
    (fun v p a b he => ⟨fun i j hi hj => (ihh v p a b he).1.2 i j
        ((domI _ _ _ _).mpr (hi.imp id (hall i))) ((domI _ _ _ _).mpr (hj.imp id (hall j))),
      (ihh v p a b he).2⟩)
    (by
      cases h with
      | none => rfl
      | some q => obtain ⟨v,p,a,b⟩ := q; exact ⟨rfl,st.handler,rfl⟩)
  obtain ⟨perm,hp⟩ := hperm R
  refine ⟨perm,res,rst,?_,?_⟩
  · rw [call_some (s := {st with permute := perm}) (h1p perm) h2 h3 h4 h5 h6,hS perm R hp]
    exact hcs
  · rcases hct with hct | ⟨L',P',hct,hx⟩
    · exact Or.inl hct
    · refine Or.inr ⟨L',P',?_,hx⟩
      have := call_some (s := {st with locals := L, permute := P}) (h := colH f h) h1' h2' h3' h4' h5' h6
      rw [hT] at this
      exact this.trans hct

end Aux.M12PartA.ColourSim
