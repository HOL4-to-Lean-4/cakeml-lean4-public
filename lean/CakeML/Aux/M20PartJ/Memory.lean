import CakeML.Aux.M6PartA.Heap
import CakeML.Aux.M20PartJ.Store
open Classical HOL asm backend_common stackLang stack_remove misc stackSem
open wordSem (word_loc Word)
noncomputable section
namespace Aux.M20PartJ
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {α C F : Type}

open set_sep Aux.M6PartA

abbrev Cell (α : Type) := word α × word_loc α
abbrev Region (α : Type) := HOL.set (HOL.set (Cell α))
abbrev Mem (α : Type) := word α → word_loc α

theorem takeRegion {x : word α} {n : Nat} {p : Region α} {s : HOL.set (Cell α)}
    (h : STAR (word_list_exists x n) p s) :
    ∃ xs, xs.length = n ∧ STAR (word_list x xs) p s := by
  obtain ⟨u,v,sp,⟨xs,a,b,sp',ha,hb⟩,hv⟩ := h
  obtain ⟨eb,en⟩ := hb
  have ea : a = u := by
    rw [← sp'.1]
    funext z; simp [UNION, eb, EMPTY]
  exact ⟨xs,en,u,v,sp,ea ▸ ha,hv⟩

theorem splitLeft {s u v : HOL.set (Cell α)} (h : SPLIT s (u,v)) : SUBSET u s := by
  intro x hx
  rw [← h.1]
  exact Or.inl hx

theorem splitRight {s u v : HOL.set (Cell α)} (h : SPLIT s (u,v)) : SUBSET v s := by
  intro x hx
  rw [← h.1]
  exact Or.inr hx

theorem wordAt {s : HOL.set (Cell α)} {x : word α} {xs : List (word_loc α)}
    (h : word_list x xs s) (i : Nat) (hi : i < xs.length) :
    ∃ v, s (atWord x i,v) := by
  induction xs generalizing s x i with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨a,b,sp,ha,hb⟩ := h
    cases i with
    | zero =>
      refine ⟨y,splitLeft sp _ ?_⟩
      rw [show a = _ from ha]
      exact Or.inl (by simp [atWord,n2w])
    | succ i =>
      obtain ⟨v,hv⟩ := ih hb i (by simpa using hi)
      refine ⟨v,splitRight sp _ ?_⟩
      have he : atWord (x+bw) i = atWord x (i+1) := by
        rw [← nextAddr]
        unfold atWord
        rw [BitVec.add_assoc,BitVec.add_comm bw,← BitVec.add_assoc]
      rw [← he]
      exact hv

theorem domainAt {m : Mem α} {d : HOL.set (word α)} {x : word α}
    {n : Nat} {p : Region α} (h : STAR (word_list_exists x n) p (fun2set (m,d)))
    (i : Nat) (hi : i < n) : d (atWord x i) := by
  obtain ⟨xs,hlen,u,v,sp,ha,_⟩ := takeRegion h
  obtain ⟨y,hy⟩ := wordAt ha i (by omega)
  obtain ⟨a,he,hd⟩ := splitLeft sp _ hy
  cases he
  exact hd

theorem lengthLimit {m : Mem α} {d : HOL.set (word α)} {x : word α}
    {xs : List (word_loc α)} {p : Region α} (h : STAR (word_list x xs) p (fun2set (m,d)))
    (wrap : dimword α / width α < xs.length →
      ∃ y ys z zs b, word_list x xs = STAR (word_list x (y::ys)) (word_list b (z::zs)) ∧ b = x) :
    xs.length ≤ dimword α / width α := by
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨y,ys,z,zs,b,he,eb⟩ := wrap gt
  subst b
  rw [he] at h
  obtain ⟨a,b,sp,⟨u,v,sp',hu,hv⟩,_⟩ := h
  obtain ⟨y',hy⟩ := wordAt hu 0 (by simp)
  obtain ⟨z',hz⟩ := wordAt hv 0 (by simp)
  obtain ⟨i,ei,_⟩ := splitLeft sp _ (splitLeft sp' _ hy)
  obtain ⟨j,ej,_⟩ := splitLeft sp _ (splitRight sp' _ hz)
  have ey : y' = z' := by simp only [Prod.mk.injEq] at ei ej; grind
  subst z'
  have hi : INTER u v (atWord x 0,y') := ⟨hy,hz⟩
  rw [show INTER u v = EMPTY from sp'.2] at hi
  exact hi

theorem lastUpdate {A : Type} [Nonempty A] (ys : List A) (n : Nat) (v : A)
    (h : ys.length = n+1) :
    (LUPDATE v n ys).length = n+1 ∧ LAST (LUPDATE v n ys) = v := by
  induction n generalizing ys with
  | zero =>
    match ys with
    | [y] => exact ⟨rfl,rfl⟩
    | [] => contradiction
    | _::_::_ => simp at h
  | succ n ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hl,he⟩ := ih ys (by simpa using h)
      rw [LUPDATE]
      refine ⟨by simp [hl],?_⟩
      cases hx : LUPDATE v n ys with
      | nil => rw [hx] at hl; contradiction
      | cons a as => rw [hx] at he; exact he

def exactMem (m : Mem α) (d : HOL.set (word α)) : Region α :=
  fun s => s = fun2set (m,d)

theorem unchanged {m m' : Mem α} {d d' : HOL.set (word α)} {p : Region α}
    (h : STAR (exactMem m d) p (fun2set (m',d'))) :
    fun2set (m,d) = fun2set (m',d) := by
  obtain ⟨u,v,hs,he,_⟩ := h
  unfold exactMem at he
  subst u
  have eq (a) (ha : d a) : m a = m' a := by
    obtain ⟨b,e,_⟩ := splitLeft hs (a,m a) ⟨a,rfl,ha⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact h
  funext y
  apply propext
  constructor <;> rintro ⟨a,rfl,ha⟩ <;> exact ⟨a,by simp [eq a ha],ha⟩

theorem prepare {x z e : word α} {m h n : Nat} (_g : good_dimindex α)
    (L : Layout x z e m h n) (m0 : Mem α) (dm dh : HOL.set (word α)) (p : Region α)
    (sep : STAR (word_list_exists x ((z-x).toNat / width α)) p (fun2set (m0,dm)))
    (splitAt : ∀ (i j : Nat) (a : word α),
      (word_list_exists a (i+j) : Region α) =
        STAR (word_list_exists a i) (word_list_exists (atWord a i) j))
    (eqHeap : ∀ (xs : List (word_loc α)) (q : Region α), xs.length = h+h →
      STAR (STAR emp (word_list x xs)) q (fun2set (m0,dm)) →
      exactMem m0 dh = word_list x xs)
    (write : ∀ (xs : List (word_loc α)) (q : Region α), xs.length = n+1 →
      STAR (word_list (atWord e 48) xs) q (fun2set (m0,dm)) →
      STAR (word_list (atWord e 48) (LUPDATE (Word (n2w 0)) n xs)) q
        (fun2set (UPDATE (atWord (atWord e 48) n) (Word (n2w 0)) m0,dm))) :
    dm (z-bw) ∧ ∃ ys st, ys.length = 48 ∧ st.length = n+1 ∧ LAST st = Word (n2w 0) ∧
      STAR (word_list e ys)
        (STAR (exactMem m0 dh) (STAR p (word_list (atWord e 48) st)))
        (fun2set (UPDATE (z-bw) (Word (n2w 0)) m0,dm)) := by
  rw [L.total, splitAt, L.endHeap, splitAt 48, assoc] at sep
  obtain ⟨xs,hlen,hx⟩ := takeRegion sep
  have he := eqHeap xs _ hlen (by rw [zero]; exact hx)
  rw [← he, rotate, assoc, rotate] at hx
  have hd := domainAt hx n (Nat.lt_succ_self _)
  rw [L.top] at hd
  obtain ⟨st,hs,hst⟩ := takeRegion hx
  have hu := write st _ hs hst
  obtain ⟨hlast,elast⟩ := lastUpdate st n (Word (n2w 0)) hs
  rw [L.top, rotate] at hu
  obtain ⟨ys,hy,hys⟩ := takeRegion hu
  refine ⟨hd,ys,_,hy,hlast,elast,?_⟩
  rw [rotate (word_list (atWord e 48) _), comm (word_list (atWord e 48) _)] at hys
  exact hys

theorem rearrange (p q r t u : Region α) :
    STAR t (STAR p (STAR (STAR q r) u)) = STAR (STAR (STAR (STAR p q) r) t) u := by
  rw [← assoc p (STAR q r), ← assoc p q, rotate, ← assoc]

theorem bitmapSize {x : word α} {xs : List (word_loc α)} {n : Nat} {p : Region α}
    {m : Mem α} {dm : HOL.set (word α)} (g : good_dimindex α)
    (h : STAR (STAR (word_list x xs) (word_list_exists (atWord x xs.length) n)) p
      (fun2set (m,dm)))
    (wrap : ∀ (xs : List (word_loc α)) (a : word α), dimword α / width α < xs.length →
      ∃ y ys z zs b, word_list a xs = STAR (word_list a (y::ys)) (word_list b (z::zs)) ∧ b = a) :
    xs.length + n + 1 < dimword α := by
  rw [assoc] at h
  have hb := lengthLimit h (wrap _ _)
  rw [rotate] at h
  obtain ⟨ys,hy,hys⟩ := takeRegion h
  have hd := lengthLimit hys (wrap _ _)
  obtain ⟨hw,_,hl,_⟩ := sizes g
  rcases hw with hw|hw <;> rw [hw] at hb hd <;> omega

theorem headerOf {x z bp d de c ce : word α} {p : Region α}
    {s : state α C F} (h : STAR p (word_list_exists x ((z-x).toNat / width α))
      (fun2set (s.memory,s.mdomain)))
    (hgap : 5 ≤ (z-x).toNat / width α)
    (ha : s.memory x = Word bp)
    (hb : s.memory (word_add x bytes_in_word) = Word d)
    (hc : s.memory (word_add x (word_mul (n2w 2) bytes_in_word)) = Word de)
    (hd : s.memory (word_add x (word_mul (n2w 3) bytes_in_word)) = Word c)
    (he : s.memory (word_add x (word_mul (n2w 4) bytes_in_word)) = Word ce) :
    Header s x bp d de c ce := by
  rw [comm] at h
  unfold word_add word_mul at hc hd he
  rw [BitVec.mul_comm] at hc hd he
  have hx := domainAt h 0 (by omega)
  rw [show atWord x 0 = x by simp [atWord,n2w]] at hx
  exact ⟨hx,ha,domainAt h 1 (by omega),by rw [firstAddr]; exact hb,
    domainAt h 2 (by omega),hc,domainAt h 3 (by omega),hd,domainAt h 4 (by omega),he⟩

theorem roundTrip (x : word α) : (n2w (w2n x) : word α) = x := by
  simp [n2w,w2n]

theorem plusHalf (x : word α) (n : Nat) : x + n2w n * bw = atWord x n := by
  unfold atWord; rw [BitVec.mul_comm]

theorem capWord {m : Nat} (g : good_dimindex α) :
    (if m * w2n (bytes_in_word : word α) < dimword α then
      word_mul bytes_in_word (n2w m) else word_2comp (n2w 1) : word α) = cap α m := by
  rw [show w2n (bytes_in_word : word α) = width α from bytes_nat g]; rfl

theorem headerStore {α : Type} (r : Regs α) (k : Nat) (gg : Prop)
    (f : Int ⊕ Nat → word_loc α) (hf : ∀ a, f a = value r a)
    (e : word α) (v : word_loc α) (hk : 8 ≤ k) :
    e + n2w (LENGTH (MAP f (actions gg k))) * bw = atWord e 48 ∧
    REVERSE (MAP f (actions gg k)) =
      MAP (fun name => match FLOOKUP (initialStore gg k (afterRegs r k e v)) name with
        | none => Word (n2w 0)
        | some w => w) store_list := by
  refine ⟨?_,storeValues r k e v gg hk f hf⟩
  rw [plusHalf]
  simp only [LENGTH, MAP, List.length_map]
  rw [show (actions gg k).length = 48 from actionLength gg k]

end Aux.M20PartJ
