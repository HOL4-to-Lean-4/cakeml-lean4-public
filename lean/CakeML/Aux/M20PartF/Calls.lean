import CakeML.Aux.M20PartF.Sim
noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
open wordSem (Word Loc word_loc)
open backend_common (metadata)
open sptree (lookup fromAList toAList)
namespace Aux.M20PartF
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {α C F : Type} {e : Params α C} {s t : state α C F}
    {R : fmap Nat (word_loc α)} {p q : prog} {r : Option (result α)}

def Below (e : Params α C) (s : state α C F) :=
  ∀ (p : prog) (n m : Nat) (u : state α C F), u.clock < s.clock →
    alloc_arg p → Sim e p (comp n m p).1 u

def afterCall (p : prog) (l v : Nat) (exc : Option (prog × Nat × Nat))
    (z : Option (result α) × state α C F) : Option (result α) × state α C F :=
  match z.1 with
  | some (.Result x) => if x ≠ Loc l v then (some .Error,z.2) else evaluate (p,z.2)
  | some (.Exception x) => match exc with
      | none => (some (.Exception x),z.2)
      | some (h,l',v') => if x ≠ Loc l' v' then (some .Error,z.2) else evaluate (h,z.2)
  | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
  | r => (r,z.2)

def callStart (s : state α C F) (j l v : Nat) := dec_clock (set_var j (Loc l v) s)

theorem eval_call (p : prog) (s : state α C F) (j l v : Nat) (dest : Nat ⊕ Nat)
    (exc : Option (prog × Nat × Nat)) :
    evaluate (.Call (some (p,j,l,v)) dest exc,s) =
      match find_code dest (fdomsub s.regs j) s.code with
      | none => (some .Error,s)
      | some body => if s.clock = 0 then (some .TimeOut,empty_env s) else
        afterCall p l v exc (evaluate (body,callStart s j l v)) := by
  rw [evaluate]
  cases hh : find_code dest (fdomsub s.regs j) s.code <;> simp only [hh,fix_clock_evaluate] <;> rfl

def EH (e : Params α C) (exc exc' : Option (prog × Nat × Nat)) (s : state α C F) :=
  match exc,exc' with
  | none,none => True
  | some (h,l,v),some (h',l',v') =>
    l = l' ∧ v = v' ∧ ∀ u : state α C F, u.clock < s.clock → Sim e h h' u
  | _,_ => False

theorem resume {l v : Nat} {exc exc' : Option (prog × Nat × Nat)} {a : Option (result α)}
    (hp : Sim e p q s) (hx : EH e exc exc' t) (hs : s.clock < t.clock)
    (hv : OK e s) (hm : SUBMAP s.regs R) {out : state α C F}
    (he : afterCall p l v exc (a,s) = (r,out)) (hn : r ≠ some .Error) :
    OK e out ∧ ∃ T d, SUBMAP out.regs T ∧ (d = 0 ∨ a ≠ some .TimeOut) ∧
      afterCall q l v exc' (a,extra (transState e s R) d) = (r,transState e out T) := by
  cases a with
  | none => simp [afterCall] at he; exact (hn he.1.symm).elim
  | some res =>
    cases res <;> simp only [afterCall] at he ⊢
    case Result x =>
      split at he
      · cases he; contradiction
      rename_i h
      obtain ⟨ho,T,d,ht,hd⟩ := hp hv hm he hn
      exact ⟨ho,T,d,ht,.inr (by simp),by rw [if_neg h]; exact hd⟩
    case Exception x =>
      rcases exc with _ | ⟨w,b,c⟩ <;> rcases exc' with _ | ⟨w',b',c'⟩ <;>
        simp only [EH] at hx <;> try contradiction
      · cases he; exact ⟨hv,R,0,hm,.inl rfl,rfl⟩
      obtain ⟨rfl,rfl,hw⟩ := hx
      simp only at he ⊢
      split at he
      · cases he; contradiction
      rename_i h
      obtain ⟨ho,T,d,ht,hd⟩ := hw s hs hv hm he hn
      exact ⟨ho,T,d,ht,.inr (by simp),by rw [if_neg h]; exact hd⟩
    all_goals cases he <;> first | contradiction | exact ⟨hv,R,0,hm,.inl rfl,rfl⟩

theorem sub_drop (h : SUBMAP s.regs R) (j : Nat) :
    SUBMAP (fdomsub s.regs j) (fdomsub R j) := by
  intro i
  specialize h i
  simp only [FDOM,FAPPLY,fdomsub,DRESTRICT] at *
  split <;> simp_all

theorem sim_call (j l v : Nat) (dest : Nat ⊕ Nat) {exc exc' : Option (prog × Nat × Nat)}
    (hp : ∀ u : state α C F, u.clock < s.clock → Sim e p q u)
    (hx : EH e exc exc' s) (ih : Below e s) :
    Sim e (.Call (some (p,j,l,v)) dest exc) (.Call (some (q,j,l,v)) dest exc') s := by
  intro r t R h hr he hn
  rw [eval_call] at he
  split at he
  · cases he; contradiction
  rename_i body hf
  obtain ⟨n,ha,hf'⟩ := keep_code (e := e) (R := R) h.1 (sub_drop hr j) hf
  split at he
  · rename_i hz
    cases he
    apply post_zero (ok_empty h) (empty_sub FEMPTY)
    have hf'' : find_code dest (fdomsub (transState e s R).regs j) (transState e s R).code = _ := hf'
    rw [eval_call,hf'']
    simp only [if_pos (show (transState e s R).clock = 0 from hz)]
    rfl
  rename_i hz
  let u := callStart s j l v
  have hu : u.clock < s.clock := by simp [u,callStart,dec_clock,set_var]; omega
  cases hb : evaluate (body,u) with
  | mk a z =>
    change afterCall p l v exc (evaluate (body,u)) = (r,t) at he
    rw [hb] at he
    have hne : a ≠ some .Error := by
      rintro rfl
      simp [afterCall] at he
      exact hn he.1.symm
    obtain ⟨hzok,S,d,hS,hd⟩ := ih body n (next_lab body 2) u hu ha h (upd hr j (Loc l v)) hb hne
    have hlt := Nat.lt_of_le_of_lt (evaluate_clock _ _ _ _ hb) hu
    obtain ⟨ht,T,f,hT,hf0,hout⟩ := resume (hp z hlt) hx hlt hzok hS he hn
    refine ⟨ht,T,d+f,hT,?_⟩
    rw [eval_call]
    have hfind : find_code dest (fdomsub (extra (transState e s R) (d+f)).regs j)
        (extra (transState e s R) (d+f)).code = _ := hf'
    rw [hfind]
    have hnz : (extra (transState e s R) (d+f)).clock ≠ 0 := by change s.clock + _ ≠ 0; omega
    simp only [if_neg hnz]
    have hu' : callStart (extra (transState e s R) (d+f)) j l v =
        extra (transState e u (FUPDATE R (j,Loc l v))) (d+f) := by
      simp [u,callStart,dec_clock,set_var,extra,transState]; omega
    rw [hu']
    have hd' : evaluate ((comp n (next_lab body 2) body).1,
        extra (transState e u (FUPDATE R (j,Loc l v))) (d+f)) = (a,extra (transState e z S) f) := by
      rcases hf0 with rfl | hne'
      · exact hd
      · simpa only [extra,Nat.add_assoc] using evaluate_add_clock _ _ _ _ f hd hne'
    rw [hd']
    exact hout

def jump (p : prog) (s : state α C F) :=
  if s.clock = 0 then (some result.TimeOut,empty_env s) else
    let z := evaluate (p,dec_clock s)
    if bad_fun_return z.1 then (some result.Error,z.2) else z

theorem sim_jump {body body' : prog} (h : OK e s) (hr : SUBMAP s.regs R)
    (he : jump body s = (r,t)) (hn : r ≠ some .Error)
    (hq : ∀ d, evaluate (q,extra (transState e s R) d) = jump body' (extra (transState e s R) d))
    (ih : s.clock ≠ 0 → Sim e body body' (dec_clock s)) : Post e q s R r t := by
  unfold jump at he
  split at he
  · rename_i hz
    cases he
    refine ⟨ok_empty h,FEMPTY,0,empty_sub _,?_⟩
    rw [hq,jump,if_pos (show (extra (transState e s R) 0).clock = 0 from hz)]
    rfl
  rename_i hz
  cases hb : evaluate (body,dec_clock s) with
  | mk a u =>
    simp only [hb] at he
    split at he
    · cases he; contradiction
    rename_i hg
    cases he
    obtain ⟨ht,T,d,hT,hd⟩ := ih hz h hr hb hn
    refine ⟨ht,T,d,hT,?_⟩
    rw [hq,jump,if_neg (show (extra (transState e s R) d).clock ≠ 0 by change s.clock + d ≠ 0; omega)]
    have heq : dec_clock (extra (transState e s R) d) = extra (transState e (dec_clock s) R) d := by
      simp [dec_clock,extra,transState]; omega
    simp only [heq,hd,if_neg hg]

theorem sim_tail (dest : Nat ⊕ Nat) (exc : Option (prog × Nat × Nat)) (ih : Below e s) :
    Sim e (.Call none dest exc) (.Call none dest none) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he
  · cases he; contradiction
  rename_i body hf
  split at he
  · cases he; contradiction
  obtain ⟨n,ha,hf'⟩ := keep_code (e := e) (R := R) h.1 hr hf
  simp only [fix_clock_evaluate] at he
  refine sim_jump (body := body) (body' := (comp n (next_lab body 2) body).1) h hr he hn ?_ ?_
  · intro d
    have hh : find_code dest (extra (transState e s R) d).regs (extra (transState e s R) d).code = _ := hf'
    rw [evaluate,hh]
    simp [jump,fix_clock_evaluate]
  · intro hz
    exact ih _ _ _ _ (by simp [dec_clock]; omega) ha

theorem sim_lower (i j k : Nat) (ih : Below e s) :
    Sim e (.JumpLower i j k) (.JumpLower i j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he <;> try cases he; contradiction
  rename_i x y hi hj
  split at he
  · rename_i hxy
    split at he <;> try cases he; contradiction
    rename_i body hf
    obtain ⟨n,ha,hf'⟩ := keep_code (e := e) (R := R) h.1 hr hf
    refine sim_jump (body := body) (body' := (comp n (next_lab body 2) body).1) h hr he hn ?_ ?_
    · intro d
      have hh : find_code (.inl k) (extra (transState e s R) d).regs (extra (transState e s R) d).code = _ := hf'
      rw [evaluate,read_extra e hr hi,read_extra e hr hj]
      simp only [if_pos hxy,hh,jump]
    · intro hz
      exact ih _ _ _ _ (by simp [dec_clock]; omega) ha
  · rename_i hxy
    cases he
    apply post_zero h hr
    rw [evaluate,extend_read e hr hi,extend_read e hr hj]
    simp only [if_neg hxy]

theorem sim_raw (k : Nat) (ih : Below e s) :
    Sim e (.RawCall k) (.RawCall k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he
  · cases he; contradiction
  rename_i body md hb
  cases body <;> simp only [dest_Seq] at he <;> try cases he; contradiction
  rename_i p q
  have ha := (h.1 _ _ hb).2
  simp only [alloc_arg] at ha
  let m := (comp k (next_lab (.Seq p q) 2) p).2
  refine sim_jump (body := q) (body' := (comp k m q).1) h hr he hn ?_ ?_
  · intro d
    have hh := ok_code (e := e) (R := R) h.1 hb
    change lookup k (extra (transState e s R) d).code = _ at hh
    rw [evaluate,hh]
    simp only [comp,dest_Seq,jump,m]
  · intro hz
    exact ih _ _ _ _ (by simp [dec_clock]; omega) ha.2

end Aux.M20PartF
