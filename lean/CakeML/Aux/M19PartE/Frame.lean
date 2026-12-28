import CakeML.Aux.M19PartE.Append
open Classical HOL set_sep
open data_to_word_memoryProof (word_list_exists_thm)
open misc (word_list word_list_exists)
open wordSem (word_loc)
namespace Aux.M19PartE
noncomputable section

theorem rotate {δ : Type} (p q r : set (set δ)) :
    STAR (STAR p q) r = STAR q (STAR p r) := by
  funext s
  simp only [STAR, SPLIT, DISJOINT, funext_iff, UNION, INTER, EMPTY, eq_iff_iff]
  constructor
  · rintro ⟨a,b,⟨hab,dab⟩,⟨c,d,⟨hcd,dcd⟩,pc,qd⟩,rb⟩
    refine ⟨d,UNION c b,⟨?_,?_⟩,qd,c,b,⟨?_,?_⟩,pc,rb⟩ <;>
      funext i <;> have h1 := congrFun hab i <;> have h2 := congrFun dab i <;>
      have h3 := congrFun hcd i <;> have h4 := congrFun dcd i <;>
      simp only [UNION,INTER,EMPTY] at h1 h2 h3 h4 ⊢ <;> grind
  · rintro ⟨a,b,⟨hab,dab⟩,qa,⟨c,d,⟨hcd,dcd⟩,pc,rd⟩⟩
    refine ⟨UNION c a,d,⟨?_,?_⟩,⟨c,a,⟨?_,?_⟩,pc,qa⟩,rd⟩ <;>
      funext i <;> have h1 := congrFun hab i <;> have h2 := congrFun dab i <;>
      have h3 := congrFun hcd i <;> have h4 := congrFun dcd i <;>
      simp only [UNION,INTER,EMPTY] at h1 h2 h3 h4 ⊢ <;> grind

variable {α : Type} [Nonempty α] {a : word α} {n : Nat}
  {m : word α → word_loc α} {dm : word α → Prop} {f : set (set (word α × word_loc α))}

theorem updateOne {w : word_loc α} (x : word_loc α)
    (h : STAR (one (a,w)) f (fun2set (m,dm))) :
    STAR (one (a,x)) f (fun2set (UPDATE a x m,dm)) := by
  obtain ⟨u,v,⟨hu,hd⟩,hw,hf⟩ := h
  change u = _ at hw
  subst u
  have he (b : word α) (y : word_loc α) : ((b = a ∧ y = w) ∨ v (b,y)) ↔ y = m b ∧ dm b := by
    simpa [UNION,INSERT,EMPTY,and_assoc,fun2set] using congrFun hu (b,y)
  have hm := (he a w).mp (Or.inl ⟨rfl,rfl⟩)
  have hn (y : word_loc α) : ¬v (a,y) := by
    intro hv
    have h' := (he a y).mp (Or.inr hv)
    have : y = w := h'.1.trans hm.1.symm
    subst y
    have hd' := congrFun hd (a,w)
    simp [INTER,EMPTY,INSERT,hv] at hd'
  refine ⟨INSERT (a,x) EMPTY,v,⟨?_,?_⟩,rfl,hf⟩
  · funext ⟨b,y⟩
    by_cases hb : a = b
    · subst b
      simp [UNION,INSERT,EMPTY,and_assoc,fun2set,UPDATE,hn,hm.2]
    · simpa [UNION,INSERT,EMPTY,and_assoc,fun2set,UPDATE,hb,Ne.symm hb] using propext (he b y)
  · funext ⟨b,y⟩
    simp [INTER,EMPTY,INSERT]
    grind

theorem writeOne (x : word_loc α)
    (h : STAR (word_list_exists a (n+1)) f (fun2set (m,dm))) :
    STAR (word_list_exists (a + bytes_in_word) n) (STAR (one (a,x)) f)
      (fun2set (UPDATE a x m,dm)) := by
  rw [(word_list_exists_thm (β := Unit) (γ := word_loc α) a n).2] at h
  obtain ⟨u,v,hs,⟨w,hw⟩,hf⟩ := h
  have h1 : STAR (STAR (one (a,w)) (word_list_exists (a+bytes_in_word) n)) f
      (fun2set (m,dm)) := ⟨u,v,hs,hw,hf⟩
  have swap (p q : set (set (word α × word_loc α))) : STAR p q = STAR q p := by
    funext r
    simp only [STAR,SPLIT,DISJOINT,funext_iff,UNION,INTER,EMPTY,eq_iff_iff]
    constructor <;> rintro ⟨u,v,⟨hu,hv⟩,hp,hq⟩ <;> refine ⟨v,u,⟨?_,?_⟩,hq,hp⟩ <;>
      funext i <;> have h1 := congrFun hu i <;> have h2 := congrFun hv i <;>
      simp only [UNION,INTER,EMPTY] at h1 h2 ⊢ <;> grind
  rw [swap (one _), rotate] at h1
  rw [← rotate, swap (one _), rotate]
  exact updateOne x h1

def triple (a : word α) (x y z : word_loc α) (m : word α → word_loc α) :=
  UPDATE (a + n2w 2 * bytes_in_word) z (UPDATE (a + bytes_in_word) y (UPDATE a x m))

theorem add2 (a : word α) : a + bytes_in_word + bytes_in_word = a + n2w 2 * bytes_in_word := by
  rw [BitVec.add_assoc]
  exact congrArg (a + ·) BitVec.two_mul.symm

theorem add3 (a : word α) : a + n2w 2 * bytes_in_word + bytes_in_word = a + n2w 3 * bytes_in_word := by
  rw [BitVec.add_assoc, show (n2w 3 : word α) = n2w 2 + n2w 1 from BitVec.ofNat_add 2 1,
    BitVec.add_mul]
  change _ = a + (_ + 1#(dimindex α) * bytes_in_word)
  rw [BitVec.one_mul]

def frame3 (a : word α) (x y z : word_loc α) (f : set (set (word α × word_loc α))) :=
  STAR (one (a + n2w 2 * bytes_in_word,z)) (STAR (one (a + bytes_in_word,y)) (STAR (one (a,x)) f))

theorem writeThree (x y z : word_loc α)
    (h : STAR (word_list_exists a (n+3)) f (fun2set (m,dm))) :
    STAR (word_list_exists (a + n2w 3 * bytes_in_word) n) (frame3 a x y z f)
      (fun2set (triple a x y z m,dm)) := by
  have h2 := writeOne y (writeOne x h)
  rw [add2] at h2
  have h3 := writeOne z h2
  rw [add3] at h3
  exact h3

theorem putBack {x y z : word_loc α} {ws : List (word_loc α)}
    (h : STAR (word_list (a + n2w 3 * bytes_in_word) ws) (frame3 a x y z f) (fun2set (m,dm))) :
    STAR (word_list a (x::y::z::ws)) f (fun2set (m,dm)) := by
  simp only [word_list, rotate, add2, add3]
  exact h

theorem putLast {x y z : word_loc α}
    (h : STAR (word_list_exists (a + n2w 3 * bytes_in_word) 0) (frame3 a x y z f) (fun2set (m,dm))) :
    STAR (word_list a [x,y,z]) f (fun2set (m,dm)) := by
  apply putBack
  rw [(word_list_exists_thm (β := word_loc α) (γ := Unit) _ 0).1] at h
  exact h

end
end Aux.M19PartE
