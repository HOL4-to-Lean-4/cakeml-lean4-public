import CakeML.Aux.M3PartD.Peg

noncomputable section
namespace Aux.M3PartD
open HOL tokens gram peg cmlPEG grammar location NTproperties

theorem parse_application_spine (parent base arg : MMLnonT) (master : List (token × locs))
    (rule : ∀ xs : List mlptree, FAPPLY cmlG.rules (mkNT parent) (MAP ptree_head xs) →
      MAP ptree_head xs = [NN parent,NN arg] ∨ MAP ptree_head xs = [NN base])
    (np : ¬ nullableNT cmlG (mkNT parent)) (na : ¬ nullableNT cmlG (mkNT arg))
    (first : ∀ (p : mlptree) (pf sf : List (token × locs)), (pf.length < master.length ∨ pf = master) → valid_lptree cmlG p →
      ptree_head p = NN base → real_fringe p = MAP (PAIR_MAP TK HOL.I) pf →
      ∃ o, peg_eval cmlPEG.cmlPEG (pf ++ sf,pnt base) (Success sf [p] o))
    (next : ∀ (p : mlptree) (pf sf : List (token × locs)), pf.length < master.length → valid_lptree cmlG p →
      ptree_head p = NN arg → real_fringe p = MAP (PAIR_MAP TK HOL.I) pf →
      ∃ o, peg_eval cmlPEG.cmlPEG (pf ++ sf,pnt arg) (Success sf [p] o))
    (pt : mlptree) (pf sf : List (token × locs))
    (bound : pf.length < master.length ∨ pf = master) (valid : valid_lptree cmlG pt)
    (head : ptree_head pt = NN parent) (fr : real_fringe pt = MAP (PAIR_MAP TK HOL.I) pf)
    (fl fe) (fail : peg_eval cmlPEG.cmlPEG (sf,pnt arg) (Failure fl fe)) :
    ∃ c i args eo err, peg_eval cmlPEG.cmlPEG (pf ++ sf,pnt base) (Success i [c] eo) ∧
      peg_eval_list cmlPEG.cmlPEG (i,pnt arg) (sf,args,err) ∧
      FOLDL (fun p q => mkNd (mkNT parent) [p,q]) (mkNd (mkNT parent) [c]) (FLAT args) = pt := by
  let step (p q : mlptree) := mkNd (mkNT parent) [p,q]
  have go (sz : Nat) (p : mlptree) (size : sizeOf p = sz) (tokens suffix : List (token × locs))
      (bd : tokens.length < master.length ∨ tokens = master)
      (v : valid_lptree cmlG p) (hd : ptree_head p = NN parent)
      (f : real_fringe p = MAP (PAIR_MAP TK HOL.I) tokens) (tail err)
      (rest : peg_eval_list cmlPEG.cmlPEG (suffix,pnt arg) (sf,tail,err)) :
      ∃ c i args eo, peg_eval cmlPEG.cmlPEG (tokens ++ suffix,pnt base) (Success i [c] eo) ∧
        peg_eval_list cmlPEG.cmlPEG (i,pnt arg) (sf,args,err) ∧
        FOLDL step (mkNd (mkNT parent) [c]) (FLAT args) = FOLDL step p (FLAT tail) := by
    induction sz using Nat.strongRecOn generalizing p tokens suffix tail with
    | ind sz ih =>
      cases p with
      | Lf q =>
        obtain ⟨sym,l⟩ := q
        have mem : (sym,l) ∈ MAP (PAIR_MAP TK HOL.I) tokens := f ▸ (by simp [real_fringe])
        obtain ⟨⟨t,loc⟩,_,eq⟩ := List.mem_map.mp mem
        have hsym : TK t = sym := congrArg Prod.fst eq
        exact False.elim (by have hn : sym = NN parent := hd; rw [hn] at hsym; cases hsym)
      | Nd pair xs =>
        obtain ⟨nt,l⟩ := pair
        have eq : nt = mkNT parent := symbol.NT.inj hd
        subst nt
        have vl := v.1
        rw [valid_locs] at vl
        have vp := v.2
        rw [valid_ptree] at vp
        obtain ⟨_,hr,hvs⟩ := vp
        have cases' := rule xs hr
        have shape : (∃ x, xs = [x] ∧ ptree_head x = NN base) ∨
            ∃ x y, xs = [x,y] ∧ ptree_head x = NN parent ∧ ptree_head y = NN arg := by
          cases xs with
          | nil => simp [MAP] at cases'
          | cons x xs =>
            cases xs with
            | nil => simp_all [MAP]
            | cons y xs => cases xs <;> simp [MAP] at cases' ⊢ <;> grind
        rcases shape with ⟨x,rfl,hx⟩ | ⟨x,y,rfl,hx,hy⟩
        · have vx : valid_lptree cmlG x := ⟨vl.2 x (by simp),hvs x (by simp)⟩
          obtain ⟨eo,he⟩ := first x tokens suffix bd vx hx (by simpa [real_fringe,FLAT,MAP] using f)
          have hl := vl.1
          subst l
          exact ⟨x,suffix,tail,eo,he,rest,rfl⟩
        · have vx : valid_lptree cmlG x := ⟨vl.2 x (by simp),hvs x (by simp)⟩
          have vy : valid_lptree cmlG y := ⟨vl.2 y (by simp),hvs y (by simp)⟩
          let k := (real_fringe x).length
          have fj : real_fringe x ++ real_fringe y = MAP (PAIR_MAP TK HOL.I) tokens := by
            simpa [real_fringe,FLAT,MAP] using f
          have fx := congrArg (List.take k) fj
          have fy := congrArg (List.drop k) fj
          simp [k,MAP,← List.map_take] at fx
          simp [k,MAP,← List.map_drop] at fy
          have xp := pegSound.rfringe_length_not_nullable _ _ np x hx vx
          have yp := pegSound.rfringe_length_not_nullable _ _ na y hy vy
          have lengths := congrArg List.length fj
          simp [MAP] at lengths
          have le : tokens.length ≤ master.length := by rcases bd with h | rfl <;> omega
          have ltX : (tokens.take k).length < master.length := by simp [k,LENGTH] at *; omega
          have ltY : (tokens.drop k).length < master.length := by simp [k,LENGTH] at *; omega
          obtain ⟨o,he⟩ := next y _ suffix ltY vy hy fy
          obtain ⟨c,i,args,eo,hc,ha,hfold⟩ := ih (sizeOf x) (by subst sz; simp_wf; omega) x rfl
            (tokens.take k) (tokens.drop k ++ suffix) (Or.inl ltX) vx hx fx ([y]::tail) (.cons he rest)
          have hl := vl.1
          subst l
          refine ⟨c,i,args,eo,?_,ha,hfold⟩
          simpa only [← List.append_assoc,List.take_append_drop] using hc
  obtain ⟨c,i,args,eo,hc,ha,hf⟩ := go _ pt rfl pf sf bound valid head fr [] _ (.nil fail)
  exact ⟨c,i,args,eo,_,hc,ha,hf⟩

theorem finish_application {parent base arg : MMLnonT}
    (dom : mkNT parent ∈ FDOM cmlPEG.cmlPEG.rules)
    (rule : FAPPLY cmlPEG.cmlPEG.rules (mkNT parent) =
      seql [pnt base,pegsym.rpt (pnt arg) FLAT] (fun l => match l with
        | [] => []
        | c :: xs => [FOLDL (fun a b => mkNd (mkNT parent) [a,b]) (mkNd (mkNT parent) [c]) xs]))
    {xs sf pt c i args eo err}
    (hc : peg_eval cmlPEG.cmlPEG (xs,pnt base) (Success i [c] eo))
    (ha : peg_eval_list cmlPEG.cmlPEG (i,pnt arg) (sf,args,err))
    (fold : FOLDL (fun p q => mkNd (mkNT parent) [p,q]) (mkNd (mkNT parent) [c]) (FLAT args) = pt) :
    ∃ o, peg_eval cmlPEG.cmlPEG (xs,pnt parent) (Success sf [pt] o) := by
  subst pt
  have look : FLOOKUP cmlPEG.cmlPEG.rules (mkNT parent) = some (FAPPLY cmlPEG.cmlPEG.rules (mkNT parent)) := by
    cases h : cmlPEG.cmlPEG.rules.look (mkNT parent) with
    | none => simp [FDOM,Membership.mem,h] at dom
    | some e => simp [FLOOKUP,FAPPLY,h]
  rw [rule] at look
  have h := peg_eval.nt (f := HOL.I) look (.seq_success (.seq_success hc (.seq_success (.rpt ha) .empty)) .empty)
  exact ⟨none,by simpa [resultmap,HOL.I] using h⟩

end Aux.M3PartD
