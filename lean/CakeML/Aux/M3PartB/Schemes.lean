import CakeML.Compiler.Inference.Proofs.TypeEDeterm

noncomputable section
namespace Aux.M3PartB
open HOL infer infer_t inferProps typeSystem typeSoundInvariants unify envRel infer_eComplete infer_eSound «namespace»

theorem generalisedSchemes {s xs k b out N n z cs} (hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) xs) = (k,b,out))
    (hw : t_wfs s) (hs : check_s 0 (count N) s) (ht : EVERY (check_t 0 (count N)) xs)
    (hc : sub_completion n N s cs z) (hz : FDOM z = count N) (hout : EVERY (check_t k EMPTY) out) :
    EVERY2 tscheme_inst (xs.map (fun t => (n,convert_t (t_walkstar z t)))) (out.map (fun t => (k,convert_t t))) := by
  let vs := xs.map (t_walkstar s)
  have wz := sub_completion_wfs _ _ _ _ _ ⟨hw,hc⟩
  have cv : EVERY (check_t 0 (FDOM z)) vs := by
    rw [hz]; apply (Aux.EVERY_iff ..).mpr
    rintro v hv
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hv
    apply t_walkstar_check _ _ _ _ ⟨hw,check_s_more5 _ _ _ _ ⟨hs,fun _ h => Or.inl h⟩,?_⟩
    exact checkMono (Nat.le_refl _) (fun _ h => Or.inl h) _ ((Aux.EVERY_iff ..).mp ht _ hm)
  have tv : EVERY (fun t => SUBSET (t_vars t) (FDOM z)) vs :=
    (Aux.EVERY_iff ..).mpr (fun t hm => check_t_t_vars _ _ _ ((Aux.EVERY_iff ..).mp cv t hm))
  obtain ⟨inst,len,ci,look⟩ := (generalise_subst_exist z n ⟨wz,hc.2.2⟩).2 vs [] 0 FEMPTY _ _ _ ⟨rfl,
    by simp [SUBSET,FRANGE,FDOM,FEMPTY],by simp [MEM],tv,cv,by simp [FDOM,FEMPTY],hg⟩
  obtain ⟨dom,bounds,_,eqout⟩ := generalise_subst_empty _ _ _ _ _ hg
  have onDom (t) (hm : t ∈ vs) : SUBSET (t_vars t) (FDOM b) := by
    intro x hx
    rw [dom]; exact ⟨_,List.mem_map.mpr ⟨t,hm,rfl⟩,hx⟩
  have rng : SUBSET (FRANGE b) (count (LENGTH inst)) := by
    intro y ⟨x,hy,hxy⟩
    obtain ⟨v,he,hv⟩ := bounds x hy
    change y < LENGTH inst
    rw [len]; grind
  have per (t) (hm : t ∈ xs) :
      tscheme_inst (n,convert_t (t_walkstar z t)) (k,convert_t (infer_subst b (t_walkstar s t))) := by
    have mem : t_walkstar s t ∈ vs := List.mem_map.mpr ⟨_,hm,rfl⟩
    have cout : check_t k EMPTY (infer_subst b (t_walkstar s t)) := by
      apply (Aux.EVERY_iff ..).mp hout
      rw [eqout]
      exact List.mem_map.mpr ⟨_,mem,rfl⟩
    refine ⟨inst.map convert_t,by simpa [LENGTH] using len,check_t_to_check_freevars _ EMPTY _ cout,(Aux.EVERY_iff ..).mpr ?_,?_⟩
    · rintro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      exact check_t_to_check_freevars _ EMPTY _ (ci a ha)
    · rw [(deBruijn_subst_convert _ _).1 _ cout]
      rw [(infer_deBruijn_subst_infer_subst_walkstar z b inst () (FDOM z) ⟨rng,wz⟩).1 _ ⟨fun _ hx => look _ (onDom _ mem _ hx),(Aux.EVERY_iff ..).mp cv _ mem,onDom _ mem⟩]
      exact congrArg convert_t (sub_completion_apply _ _ _ _ _ _ _ ⟨hw,t_walkstar_idempotent _ hw _,hc⟩)
  rw [eqout]
  simp only [MAP,List.map_map,Function.comp_def]
  apply (Aux.LIST_REL_iff ..).mpr
  refine ⟨by simp,?_⟩
  intro i hi
  have hi' : i < xs.length := by simpa using hi
  simpa only [List.get_eq_getElem,List.getElem_map] using per xs[i] (List.getElem_mem hi')
theorem principalCompletion {s ts k out b N}
    (hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) ts) = (k,b,out)) (hw : t_wfs s)
    (hs : check_s 0 (count N) s) (hts : EVERY (check_t 0 (count N)) ts) :
    ∃ cs z, out = MAP (t_walkstar z) ts ∧ t_wfs z ∧ sub_completion k N s cs z ∧ EVERY (check_t k EMPTY) out := by
  obtain ⟨cs,z,rfl,wz,comp,_⟩ := generalise_complete (fun _ => True) Ttup_num _ _ _ _ _ _ _ ⟨hg,hw,hs,hts⟩
  refine ⟨cs,z,rfl,wz,comp,(Aux.EVERY_iff ..).mpr ?_⟩
  have allTypes (t) (ht : check_t 0 (count N) t) : check_t k EMPTY (t_walkstar z t) := by
    induction t using inferTypeInd with
    | uv j => exact comp.2.2 _ (comp.2.1 _ (by simpa [check_t] using ht))
    | db j => simp [check_t] at ht
    | app ts tc ih =>
      rw [(t_walkstar_eqn1 z 0 ts tc wz).2]
      simp only [check_t] at ht
      simpa [check_t,MAP] using fun t h => ih t h (ht t h)
  rintro v hv
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hv
  exact allTypes _ ((Aux.EVERY_iff ..).mp hts t hm)

theorem mappedSchemes (k s) (bs : List (ast.varN × infer_t)) :
    ienv_to_tenv ⟨alist_to_ns (ZIP (bs.map Prod.fst, ((bs.map Prod.snd).map (t_walkstar s)).map (fun t => (k,t)))), nsEmpty,nsEmpty⟩ =
      (⟨alist_to_ns (tenv_add_tvs k (convert_env s bs)),nsEmpty,nsEmpty⟩ : type_env) := by
  simp only [ienv_to_tenv,namespaceProps.nsMap_alist_to_ns,tenv_add_tvs,convert_env,MAP]
  congr 2
  induction bs with
  | nil => simp [Aux.ZIP_eq]
  | cons p ps ih =>
    rcases p with ⟨x,t⟩
    simp only [List.map_cons,Aux.ZIP_eq,List.zip_cons_cons] at ih ⊢
    congr 1

theorem fstMap2 {α β γ δ : Type} (fs : List (α × β × γ)) (ts : List δ) (h : fs.length = ts.length) :
    (MAP2 (fun (f,_,_) t => (f,t)) fs ts).map Prod.snd = ts := by
  induction fs generalizing ts with
  | nil => cases ts <;> simp_all [MAP2]
  | cons f fs ih => cases ts <;> simp_all [MAP2]

theorem funSchemes (fs : List (ast.varN × ast.varN × ast.exp)) (ts : List infer_t) (k : Nat) :
    ienv_to_tenv ⟨alist_to_ns (MAP2 (fun (f,x,e) t => (f,k,t)) fs ts),nsEmpty,nsEmpty⟩ =
      (⟨alist_to_ns (tenv_add_tvs k (MAP2 (fun (f,x,e) t => (f,convert_t t)) fs ts)),nsEmpty,nsEmpty⟩ : type_env) := by
  simp only [ienv_to_tenv,namespaceProps.nsMap_alist_to_ns,tenv_add_tvs,MAP]
  congr 2
  induction fs generalizing ts with
  | nil => cases ts <;> rfl
  | cons f fs ih => cases ts <;> simp [MAP2,ih]

end Aux.M3PartB
