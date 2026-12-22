import CakeML.Aux.M3PartB.PegChecks

noncomputable section
namespace Aux.M3PartB
open HOL grammar gram tokens location cmlPEG peg

def symbolResult (s : symbol token MMLnonT) (ts : Forest) (w : Fringe) :=
  ∃ t, ts = [t] ∧ ptree_head t = s ∧ valid_lptree cmlG t ∧ real_fringe t = w

theorem namedSymbol (n) : Checks (pnt n) (symbolResult (NN n)) := by
  rw [checksNamed]
  exact fun t h v => ⟨t,rfl,h,v,rfl⟩

theorem tokenSymbol (t) : Checks (tokeq t) (symbolResult (TK t)) := by
  rw [checksEqTok]
  exact fun l => ⟨_,rfl,rfl,leafValid _ _,leafFringe ..⟩

def combinedFringe (ts : Forest) := (ts.map real_fringe).flatten

theorem nodeFringe' (n) (cs : Forest) : real_fringe (mkNd n cs) = combinedFringe cs := nodeFringe n cs

theorem infixChecks {n p op child sep}
    (hc : Checks p (symbolResult child)) (ho : Checks op (symbolResult sep))
    (base : productions n [child]) (step : productions n [NN n, sep, child]) :
    Checks (peg_linfix (mkNT n) p op) (TreeResult (mkNT n)) := by
  rw [peg_linfix,checksSeq]
  intro ts w hp
  obtain ⟨t,rfl,ht,vt,rfl⟩ := hc _ _ hp
  rw [checksRpt]
  intro vs u hs
  let a := mkNd (mkNT n) [t]
  have va : valid_lptree cmlG a := (nodeValid ..).mpr ⟨by simpa [ht] using base,by simpa using vt⟩
  have loop (acc : mlptree) (head : ptree_head acc = NN n) (valid : valid_lptree cmlG acc) :
      TreeResult (mkNT n) [mk_linfix (mkNT n) acc (FLAT vs)] (real_fringe acc ++ u) := by
    induction hs generalizing acc with
    | nil => exact ⟨acc,rfl,head,valid,(List.append_nil _).symm⟩
    | cons first _ ih =>
      obtain ⟨x,wx,y,wy,hx,hy,rfl,rfl⟩ := first
      obtain ⟨s,rfl,sh,sv,rfl⟩ := ho _ _ hx
      obtain ⟨c,rfl,ch,cv,rfl⟩ := hc _ _ hy
      let next := mkNd (mkNT n) [acc,s,c]
      have vn : valid_lptree cmlG next := (nodeValid ..).mpr
        ⟨by simpa [head,sh,ch] using step,by simp [valid,sv,cv]⟩
      simpa [next,FLAT,mk_linfix,nodeFringe,List.append_assoc] using ih next rfl vn
  simpa [a,nodeFringe] using loop a rfl va

theorem repeatedNamed {n vs w} (h : Repeated (produces (pnt n)) vs w) :
    (∀ t ∈ FLAT vs, ptree_head t = NN n ∧ valid_lptree cmlG t) ∧ combinedFringe (FLAT vs) = w := by
  induction h with
  | nil => exact ⟨by simp [FLAT],rfl⟩
  | cons ha _ ih =>
    obtain ⟨t,rfl,ht,vt,rfl⟩ := namedSymbol n _ _ ha
    simp [FLAT,combinedFringe] at ih ⊢
    exact ⟨⟨⟨ht,vt⟩,ih.1⟩,ih.2⟩

theorem foldApplication (n arg : MMLnonT) (ts : Forest)
    (h : ∀ t ∈ ts, ptree_head t = NN arg ∧ valid_lptree cmlG t)
    (step : productions n [NN n,NN arg])
    (acc : mlptree) (ha : ptree_head acc = NN n) (va : valid_lptree cmlG acc) :
    TreeResult (mkNT n) [FOLDL (fun a b => mkNd (mkNT n) [a,b]) acc ts]
      (real_fringe acc ++ combinedFringe ts) := by
  induction ts generalizing acc with
  | nil => exact ⟨acc,rfl,ha,va,(List.append_nil _).symm⟩
  | cons t ts ih =>
    obtain ⟨ht,vt⟩ := h t (by simp)
    let next := mkNd (mkNT n) [acc,t]
    have vn : valid_lptree cmlG next := (nodeValid ..).mpr ⟨by simpa [ha,ht] using step,by simp [va,vt]⟩
    simpa [next,FOLDL,nodeFringe,combinedFringe,List.append_assoc] using
      ih (fun x hx => h x (by simp [hx])) next rfl vn

theorem patternFold (ts : Forest) (hne : ts ≠ [])
    (h : ∀ t ∈ ts, ptree_head t = NN nPbase ∧ valid_lptree cmlG t)
    (acc : mlptree) (ha : ptree_head acc = NN nPConApp) (va : valid_lptree cmlG acc) :
    TreeResult (mkNT nPapp) (ptPapply0 acc ts) (real_fringe acc ++ combinedFringe ts) := by
  induction ts generalizing acc with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨ht,vt⟩ := h t (by simp)
    cases ts with
    | nil =>
      exact ⟨_,rfl,rfl,(nodeValid ..).mpr ⟨by simp [productions,INSERT,UNION,EMPTY,ha,ht],by simp [va,vt]⟩,
        by simp [bindNT0,nodeFringe,combinedFringe]⟩
    | cons t' rest =>
      let next := bindNT0 nPConApp [acc,t]
      have vn : valid_lptree cmlG next := (nodeValid ..).mpr
        ⟨by simp [productions,INSERT,UNION,EMPTY,ha,ht],by simp [va,vt]⟩
      simpa [next,bindNT0,ptPapply0,nodeFringe,combinedFringe,List.append_assoc] using
        ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx)) next rfl vn

theorem checksUsingTree {p n Q} (h : Checks p (TreeResult (mkNT n)))
    (next : ∀ t, ptree_head t = NN n → valid_lptree cmlG t → Q [t] (real_fringe t)) : Checks p Q := by
  intro ts w out
  obtain ⟨t,rfl,hd,v,rfl⟩ := h _ _ out
  exact next t hd v

theorem applicationRule {n base arg : MMLnonT}
    (single : productions n [NN base]) (step : productions n [NN n,NN arg]) :
    Checks (seql [pnt base, peg.rpt (pnt arg) FLAT] (fun ts => match ts with
        | [] => []
        | t :: rest => [FOLDL (fun a b => mkNd (mkNT n) [a,b]) (mkNd (mkNT n) [t]) rest]))
      (TreeResult (mkNT n)) := by
  simp only [checksSeries,List.foldr_cons,List.foldr_nil,checksSeq,checksNamed,checksRpt,checksEmpty,
    List.cons_append,List.nil_append,List.append_nil]
  intro t ht vt vs w rep
  obtain ⟨hs,rfl⟩ := repeatedNamed rep
  have v : valid_lptree cmlG (mkNd (mkNT n) [t]) :=
    (nodeValid ..).mpr ⟨by simpa [ht] using single,by simpa using vt⟩
  simpa [nodeFringe] using foldApplication n arg _ hs step _ rfl v

theorem constructorApplication :
    Checks (seql [pnt nConstructorName, peg.rpt (pnt nPbase) FLAT]
      (fun ts => if ts.length = 1 then bindNT nPapp (bindNT nPbase ts) else ptPapply ts))
      (TreeResult (mkNT nPapp)) := by
  simp only [checksSeries,List.foldr_cons,List.foldr_nil,checksSeq,checksNamed,checksRpt,checksEmpty,
    List.cons_append,List.nil_append,List.append_nil]
  intro c hc vc vs w rep
  obtain ⟨hs,rfl⟩ := repeatedNamed rep
  cases eq : FLAT vs with
  | nil =>
    simp [TreeResult,bindNT,bindNT0,nodeValid,productions,INSERT,UNION,EMPTY,hc,vc,
      nodeHead,nodeFringe,combinedFringe]
  | cons t rest =>
    rw [eq] at hs
    have va : valid_lptree cmlG (bindNT0 nPConApp [c]) :=
      (nodeValid ..).mpr ⟨by simp [productions,INSERT,UNION,EMPTY,hc],by simp [vc]⟩
    simpa [eq,ptPapply,bindNT0,nodeFringe] using
      patternFold (t::rest) (by simp) hs (bindNT0 nPConApp [c]) rfl va

end Aux.M3PartB
