import CakeML.Compiler.Backend.Proofs.DataToWordProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.DataProps

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open sptree (lookup domain)
open backend_common (metadata)

open data_to_word_gcProof
open data_to_word (adjust_var config)
open dataSem (v)
open wordSem (word_loc Loc)
open sptree (fromAList toAList inter alist_insert)

variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]

abbrev joined (d : spt v) (w : spt (word_loc A)) :=
  join_env d (toAList (inter w (adjust_set d)))

omit [Nonempty A] in
theorem joined_iff (d : spt v) (w : spt (word_loc A)) (x : v) (y : word_loc A) :
    (x,y) ∈ joined d w ↔ ∃ i, lookup i d = some x ∧ lookup (adjust_var i) w = some y := by
  simp only [joined,join_env,MAP,Aux.FILTER_eq,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,z⟩,⟨hm,hn,he⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have hl := (Aux.M12PartC.mem_toAList _ _ _).mp hm
    rw [Aux.lookup_inter] at hl
    let i := (j-2)/2
    have a : adjust_var i = j := by
      rw [Aux.EVEN_iff] at he
      unfold adjust_var i
      omega
    refine ⟨i,?_,?_⟩
    · have is : IS_SOME (lookup i d) := by
        rw [← lookup_adjust_var_adjust_set_SOME_UNIT, a]
        cases e : lookup j (adjust_set d) with
        | none => rw [e] at hl; contradiction
        | some u => cases u; rfl
      change lookup i d = some (THE (lookup i d))
      cases e : lookup i d <;> simp [e,IS_SOME,THE] at is ⊢
    · rw [a]
      cases e : lookup j (adjust_set d) <;> rw [e] at hl <;> first | contradiction | exact hl
  · rintro ⟨i,hd,hw⟩
    refine ⟨(adjust_var i,y),⟨(Aux.M12PartC.mem_toAList _ _ _).mpr ?_,?_,?_⟩,?_⟩
    · have e : lookup (adjust_var i) (adjust_set d) = some () := by
        rw [lookup_adjust_var_adjust_set_SOME_UNIT,hd]; trivial
      rw [Aux.lookup_inter,e]; exact hw
    · exact adjust_var_NOT_0 i
    · rw [Aux.EVEN_iff]; unfold adjust_var; omega
    · have e : (adjust_var i - 2) / 2 = i := by unfold adjust_var; omega
      simp [e,hd,THE]

abbrev putD (ns : List Nat) (xs : List v) (d : spt v) :=
  sptree.union (fromAList (ZIP (ns,xs))) d
abbrev putW (ns : List Nat) (ys : List (word_loc A)) (w : spt (word_loc A)) :=
  alist_insert (ns.map adjust_var) ys w

/-- Both environments retain their old binding or select the same position
in the list of returned pairs. -/
theorem put_lookup (ns : List Nat) (xs : List v) (ys : List (word_loc A))
    (d : spt v) (w : spt (word_loc A)) (i : Nat)
    (hx : ns.length = xs.length) (hy : xs.length = ys.length) :
    (lookup i (putD ns xs d) = lookup i d ∧ lookup (adjust_var i) (putW ns ys w) = lookup (adjust_var i) w) ∨
    ∃ x y, (x,y) ∈ ZIP (xs,ys) ∧ lookup i (putD ns xs d) = some x ∧
      lookup (adjust_var i) (putW ns ys w) = some y := by
  induction ns generalizing xs ys with
  | nil => simp [putD,putW,ZIP,fromAList,alist_insert,Aux.lookup_union,Aux.lookup_LN]
  | cons n ns ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        specialize ih xs ys hx hy
        simp only [putD,putW,ZIP,fromAList,List.map_cons,alist_insert,Aux.lookup_union,Aux.lookup_insert] at ih ⊢
        by_cases e : i = n
        · subst i
          exact .inr ⟨x,y,by simp,by simp,by simp⟩
        have ne : adjust_var i ≠ adjust_var n := by unfold adjust_var; omega
        simp only [if_neg e,if_neg ne]
        rcases ih with a | ⟨v,z,h,a,b⟩
        · exact .inl a
        · exact .inr ⟨v,z,List.mem_cons_of_mem _ h,a,b⟩

omit [Nonempty A] in
theorem put_zero (ns : List Nat) (ys : List (word_loc A)) (w : spt (word_loc A)) :
    lookup 0 (putW ns ys w) = lookup 0 w := by
  induction ns generalizing ys with
  | nil => rfl
  | cons n ns ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [putW,List.map_cons,alist_insert,Aux.lookup_insert,if_neg (Ne.symm (adjust_var_NOT_0 n))]
      exact ih ys

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem stackZero (s : dataSem.state C F) (t u : wordSem.state A C F)
    (i j : Nat) (ll : List (Nat × Nat))
    (hr : LIST_REL stack_rel s.stack t.stack)
    (hc : LIST_REL contains_loc t.stack ((i,j)::ll))
    (he : wordSem.pop_env t = some u) : lookup 0 u.locals = some (Loc i j) := by
  unfold wordSem.pop_env at he
  cases et : t.stack with
  | nil => rw [et] at he; contradiction
  | cons fr tl =>
    rcases fr with ⟨m,ws,vs,k⟩
    rw [et] at hr hc he
    have h0 : ALOOKUP ws 0 = some (Loc i j) := hc.1
    have nz : EVERY (fun (n,_) => ¬n = 0 ∧ EVEN n) vs := by
      cases es : s.stack with
      | nil => rw [es] at hr; contradiction
      | cons fr' tl' =>
        rw [es] at hr
        have h := hr.1
        cases fr' <;> rcases k with _ | ⟨a,b,c⟩ <;>
          simp only [stack_rel] at h <;> first | contradiction | exact h.1 | exact h.1.1
    have e : ALOOKUP vs 0 = none := by
      cases h : ALOOKUP vs 0 with
      | none => rfl
      | some z => exact ((Aux.EVERY_iff _ _).mp nz _ (Aux.ALOOKUP_some_mem _ _ _ h)).1 rfl |>.elim
    have r : lookup 0 (sptree.union (fromAList vs) (fromAList ws)) = some (Loc i j) := by
      rw [Aux.lookup_union,Aux.lookup_fromAList,Aux.lookup_fromAList,e,h0]
    rcases k with _ | ⟨a,b,c⟩ <;> cases he <;> exact r

omit [Nonempty C] [Nonempty F] in
theorem setMany {s : dataSem.state C F} {t : wordSem.state A C F}
    {c : config} {i j : Nat} {ll : List (Nat × Nat)}
    (ns : List Nat) (xs : List v) (ys : List (word_loc A))
    (hx : ns.length = xs.length) (hy : xs.length = ys.length)
    (hz : lookup 0 t.locals = some (Loc i j))
    (hr : state_rel c i j s t (some (ZIP (xs,ys))) ll) :
    state_rel c i j (dataSem.set_vars ns xs s) (wordSem.set_vars (MAP adjust_var ns) ys t) none ll := by
  obtain ⟨a,b,d,e,f,g,h,k,l,m,p,_,vars,q,r,u,v1,v2,v3,v4,
    heap,lim,base,sp,sp1,gens,mem,inv,sz,le⟩ := hr
  have key := fun n => put_lookup ns xs ys s.locals t.locals n hx hy
  refine ⟨a,b,d,e,f,g,h,k,l,m,p,fun _ => (put_zero ns ys t.locals).trans hz,?_,q,r,u,v1,v2,v3,v4,
    heap,lim,base,sp,sp1,gens,mem,?_,sz,le⟩
  · intro n
    change IS_SOME (lookup n (putD ns xs s.locals)) → IS_SOME (lookup (adjust_var n) (putW ns ys t.locals))
    rcases key n with ⟨hd,hw⟩ | ⟨_,_,_,hd,hw⟩ <;> rw [hd,hw]
    · exact vars n
    · exact fun _ => trivial
  · apply data_to_word_memoryProof.word_ml_inv_rearrange _ _ _ _ _ _ _ _ _ _ _ _ _ inv
    rintro ⟨x,y⟩ hm
    simp only [dataSem.set_vars,wordSem.set_vars,MAP,APPEND,MEM,List.nil_append,List.mem_append] at hm ⊢
    rcases hm with (hm | hm) | hm
    · left; left
      obtain ⟨n,hn,hn'⟩ := (joined_iff (putD ns xs s.locals) (putW ns ys t.locals) x y).mp hm
      rcases key n with ⟨a1,a2⟩ | ⟨x',y',h',a1,a2⟩
      · exact .inr ((joined_iff _ _ _ _).mpr ⟨n,a1.symm.trans hn,a2.symm.trans hn'⟩)
      · cases Option.some.inj (a1.symm.trans hn)
        cases Option.some.inj (a2.symm.trans hn')
        exact .inl h'
    · exact .inl (.inr hm)
    · exact .inr hm

theorem restore {s s' : dataSem.state C F} {t : wordSem.state A C F}
    {c : config} {q l : Nat} {locs : List (Nat × Nat)}
    (ns : List Nat) (xs : List v) (ys : List (word_loc A))
    (hx : ns.length = xs.length) (hy : xs.length = ys.length)
    (hr : state_rel c q l s t (some (ZIP (xs,ys))) locs) (hp : dataSem.pop_env s = some s') :
    ∃ u i j ll, wordSem.pop_env t = some u ∧ locs = (i,j)::ll ∧
      state_rel c i j (dataSem.set_vars ns xs s') (wordSem.set_vars (MAP adjust_var ns) ys u) none ll := by
  obtain ⟨u,i,j,ll,he,rfl,hu⟩ := state_rel_pop_env_IMP _ _ _ _ _ _ _ _ ⟨hr,hp⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,stack,loc,_⟩ := hr
  exact ⟨u,i,j,ll,he,rfl,setMany ns xs ys hx hy (stackZero s t u i j ll stack loc he) hu⟩

end Aux.M19PartN
