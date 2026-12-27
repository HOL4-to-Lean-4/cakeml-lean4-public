import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRemove
import CakeML.Aux.PartA.Basic

open Classical HOL set_sep
noncomputable section
namespace Aux.M20PartH

variable {α β : Type}
theorem dj (u v : set α) : DISJOINT u v ↔ ∀ x, u x → v x → False := by
  change ((fun x => u x ∧ v x) = fun _ => False) ↔ _
  simp [funext_iff]

theorem comm (A B : set (set α)) : STAR A B = STAR B A := by
  suffices ∀ P Q : set (set α), ∀ s, STAR P Q s → STAR Q P s from
    funext fun s => propext ⟨this A B s, this B A s⟩
  rintro P Q s ⟨u,v,⟨e,d⟩,p,q⟩
  exact ⟨v,u,⟨(show UNION v u = UNION u v by funext x; simp [UNION, or_comm]).trans e,
    (dj _ _).mpr fun x h k => (dj u v).mp d x k h⟩,q,p⟩

theorem assoc (A B C : set (set α)) : STAR (STAR A B) C = STAR A (STAR B C) := by
  funext s
  apply propext
  constructor
  · rintro ⟨uv,w,⟨rfl,d⟩,⟨u,v,⟨rfl,f⟩,a,b⟩,c⟩
    have hd := (dj (UNION u v) w).mp d
    exact ⟨u, UNION v w, ⟨by funext x; simp [UNION, or_assoc], (dj _ _).mpr fun x h k =>
      k.elim ((dj u v).mp f x h) (hd x (.inl h))⟩, a,
      v,w,⟨rfl,(dj _ _).mpr fun x h => hd x (.inr h)⟩, b,c⟩
  · rintro ⟨u,vw,⟨rfl,d⟩,a,⟨v,w,⟨rfl,f⟩,b,c⟩⟩
    have hd := (dj u (UNION v w)).mp d
    exact ⟨UNION u v, w, ⟨by funext x; simp [UNION, or_assoc], (dj _ _).mpr fun x h k =>
      h.elim (fun l => hd x l (.inr k)) (fun l => (dj v w).mp f x l k)⟩,
      ⟨u,v,⟨rfl,(dj _ _).mpr fun x h k => hd x h (.inl k)⟩, a,b⟩, c⟩

theorem graph {m : α → β} {d : set α} {x : α} {y : β} :
    fun2set (m,d) (x,y) ↔ d x ∧ m x = y := by
  constructor
  · rintro ⟨a,e,h⟩
    cases e
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨x,rfl,h⟩

theorem atCell {m : α → β} {d : set α} {x : α} {y : β} {P : set (set (α × β))}
    (h : STAR (one (x,y)) P (fun2set (m,d))) : d x ∧ m x = y := by
  obtain ⟨u,v,⟨e,_⟩,rfl,_⟩ := h
  apply graph.mp
  rw [← e]
  exact .inl (.inl rfl)

theorem updateGraph {m sm : α → β} {d sd : set α} {v : set (α × β)} {x : α}
    (hx : sd x) (h : SPLIT (fun2set (m,d)) (fun2set (sm,sd),v)) (y : β) :
    SPLIT (fun2set (UPDATE x y m,d)) (fun2set (UPDATE x y sm,sd),v) := by
  obtain ⟨e,dis⟩ := h
  have hv (z : β) : ¬ v (x,z) := by
    intro hz
    have hu : fun2set (m,d) (x,z) := by rw [← e]; exact .inr hz
    have ht : fun2set (m,d) (x,sm x) := by rw [← e]; exact .inl (graph.mpr ⟨hx,rfl⟩)
    have he := (graph.mp hu).2.symm.trans (graph.mp ht).2
    subst z
    exact (dj _ _).mp dis _ (graph.mpr ⟨hx,rfl⟩) hz
  constructor
  · funext ⟨a,b⟩
    have he := congrFun e (a,b)
    change (fun2set (sm,sd) (a,b) ∨ v (a,b)) = fun2set (m,d) (a,b) at he
    change (fun2set (UPDATE x y sm,sd) (a,b) ∨ v (a,b)) = fun2set (UPDATE x y m,d) (a,b)
    by_cases ha : x = a
    · subst a
      have hm : fun2set (m,d) (x,sm x) := by rw [← e]; exact .inl (graph.mpr ⟨hx,rfl⟩)
      simp [graph, hx, (graph.mp hm).1, hv, UPDATE]
    · simpa only [graph, UPDATE, if_neg ha] using he
  · apply (dj _ _).mpr
    rintro ⟨a,b⟩ h1 h2
    by_cases ha : x = a
    · subst a; exact hv _ h2
    · apply (dj _ _).mp dis _ _ h2
      simpa only [graph, UPDATE, if_neg ha] using h1

theorem putCell {m : α → β} {d : set α} {x : α} {y : β} {P : set (set (α × β))}
    (h : STAR (one (x,y)) P (fun2set (m,d))) (z : β) :
    STAR (one (x,z)) P (fun2set (UPDATE x z m,d)) := by
  obtain ⟨u,v,h,rfl,hv⟩ := h
  have cell (f : α → β) : fun2set (f,fun a => a = x) = INSERT (x,f x) EMPTY := by
    funext ⟨a,b⟩
    simp [graph, INSERT, EMPTY]
    grind
  have he := cell (fun _ => y)
  rw [← he] at h
  have hh := updateGraph (sd := fun a => a = x) (x := x) rfl h z
  rw [cell, show UPDATE x z (fun _ => y) x = z by simp [UPDATE]] at hh
  exact ⟨_,v,hh,rfl,hv⟩

theorem addr (b : word α) (n i : Nat) :
    word_add b (word_mul bytes_in_word (n2w (n+i))) =
      word_add (word_add b (word_mul bytes_in_word (n2w n))) (word_mul bytes_in_word (n2w i)) := by
  simp only [word_add, word_mul, n2w, BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc]

theorem next (b : word α) (n : Nat) :
    word_add b (word_mul bytes_in_word (n2w (n+1))) =
      word_add (b + bytes_in_word) (word_mul bytes_in_word (n2w n)) := by
  rw [Nat.add_comm, addr]
  simp [word_add, word_mul, n2w]

theorem len (l : List α) (i : Nat) (x : α) : LENGTH (LUPDATE x i l) = LENGTH l := by
  induction l generalizing i with
  | nil => simp [LUPDATE]
  | cons a l ih => cases i <;> simp_all [LUPDATE, LENGTH]


open stackSem stackLang stack_remove
open wordSem (Word word_op)
variable {γ : Type}

theorem seq (p q : prog) (s : state α β γ) :
    evaluate (.Seq p q,s) = let z := evaluate (p,s); if z.1 = none then evaluate (q,z.2) else z := by
  rw [evaluate_def]

theorem skip (s : state α β γ) : evaluate (.Skip,s) = (none,s) := by rw [evaluate_def]

theorem ein (i : asm.inst) (s : state α β γ) :
    evaluate (.Inst i,s) = match inst i s with | some t => (none,t) | none => (some .Error,s) := by
  rw [evaluate_def]
  dsimp only
  cases inst i s <;> rfl

theorem plus (r : Nat) (j : Int) (s : state α β γ) (w : word α)
    (h : FLOOKUP s.regs r = some (Word w)) :
    evaluate (.Inst (.Arith (.Binop .Add r r (.Imm j))),s) =
      (none, set_var r (Word (word_add w (i2w j))) s) := by
  simp [ein, inst, assign, word_exp, get_var, h, word_op, set_word, word_add, n2w]

theorem minus (r : Nat) (j : Int) (s : state α β γ) (w : word α)
    (h : FLOOKUP s.regs r = some (Word w)) :
    evaluate (.Inst (.Arith (.Binop .Sub r r (.Imm j))),s) =
      (none, set_var r (Word (word_sub w (i2w j))) s) := by
  simp [ein, inst, assign, word_exp, get_var, h, word_op, set_word, word_sub]

theorem natWord (n : Nat) : (i2w (int_of_num n) : word α) = n2w n := by
  have e : Num (int_of_num n) = n := by
    have h := Classical.epsilon_spec (p := fun m : Nat => if 0 ≤ int_of_num n then int_of_num n = (m : Int) else int_of_num n = -(m : Int)) ⟨n, by simp [int_of_num]⟩
    rw [if_pos (Int.natCast_nonneg _)] at h
    exact (Int.ofNat_inj.mp h).symm
  rw [i2w, if_neg (by unfold int_of_num; omega), e]

theorem offset (aw : asm.arch_width) (n : Nat) :
    (i2w (word_offset aw n) : word α) = n2w (asm.arch_bytes aw * n) := by
  exact natWord _

theorem offset_sum (aw : asm.arch_width) (n m : Nat) :
    (i2w (word_offset aw (n+m)) : word α) = i2w (word_offset aw n) + i2w (word_offset aw m) := by
  simp only [offset, n2w, Nat.mul_add, BitVec.ofNat_add]

theorem look (f : fmap α β) (i j : α) (v : β) :
    FLOOKUP (FUPDATE f (i,v)) j = if j = i then some v else FLOOKUP f j := rfl

theorem collapse (f : fmap α β) (i : α) (u v : β) :
    FUPDATE (FUPDATE f (i,u)) (i,v) = FUPDATE f (i,v) := by
  apply Aux.fmap_ext
  intro j
  simp [Aux.look_FUPDATE]
  split <;> simp_all

theorem combine {p q : prog} {s t u : state α β γ} {c d : Nat} {r : Option (result α)}
    (hp : evaluate (p,{s with clock := s.clock+c}) = (none,t))
    (hq : evaluate (q,{t with clock := d+t.clock}) = (r,u)) :
    evaluate (.Seq p q,{s with clock := (s.clock+c)+d}) = (r,u) := by
  have hh := stackProps.evaluate_add_clock _ _ _ _ d hp (by simp)
  rw [seq]
  dsimp only at hh
  rw [hh]
  simpa only [Nat.add_comm d t.clock, if_true] using hq

theorem offEq {aw : asm.arch_width} (h : asm.arch_width_bits aw = dimindex α) (n : Nat) :
    (i2w (word_offset aw n) : word α) = word_mul bytes_in_word (n2w n) := by
  have e : dimindex α / 8 = asm.arch_bytes aw := by rw [← h]; cases aw <;> rfl
  simp only [offset, bytes_in_word, e, n2w, word_mul, BitVec.ofNat_mul]

theorem negNat (n : Nat) : (i2w (-(int_of_num n)) : word α) = -(i2w (int_of_num n)) := by
  rw [natWord]
  cases n with
  | zero =>
    rw [show -int_of_num 0 = int_of_num 0 by rfl, natWord]
    simp [n2w]
  | succ n =>
    rw [i2w, if_pos (by unfold int_of_num; omega), Int.neg_neg]
    have h := natWord (α := α) (n+1)
    rw [i2w, if_neg (by unfold int_of_num; omega)] at h
    rw [h]

def key : store_name → Nat
  | .NextFree => 0
  | .EndOfHeap => 1
  | .HeapLength => 2
  | .OtherHeap => 3
  | .TriggerGC => 4
  | .AllocSize => 5
  | .Handler => 6
  | .Globals => 7
  | .GlobReal => 8
  | .ProgStart => 9
  | .BitmapBase => 10
  | .GenStart => 11
  | .CodeBuffer => 12
  | .CodeBufferEnd => 13
  | .BitmapBuffer => 14
  | .BitmapBufferEnd => 15
  | .CurrHeap => 48
  | .Temp w => 16 + w.toNat

theorem unique : store_list.Nodup := by
  have aux (l : List store_name) : (l.map key).Nodup → l.Nodup := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.nodup_cons, List.nodup_cons]
      exact fun h => ⟨fun j => h.1 (List.mem_map_of_mem j), ih h.2⟩
  apply aux
  simp only [store_list, List.map_cons, List.map_nil, key]
  simp [show 2 ^ dimindex (Fin 5) = 32 by rw [Aux.dimindex_fin 5 (by decide)]]

def value (f : fmap store_name (wordSem.word_loc α)) (n : store_name) :=
  match FLOOKUP f n with
  | none => Word (n2w 0)
  | some x => x

theorem factor (R : word α → List β → set (set (word α × β)))
    (cons : ∀ a x xs, R a (x::xs) = STAR (one (a-bytes_in_word,x)) (R (a-bytes_in_word) xs))
    (c : word α) (name : store_name) (f : store_name → β)
    (l : List store_name) (n : Nat) (mem : name ∈ l) (nd : l.Nodup) :
    ∃ i P, INDEX_FIND n (fun j => j = name) l = some (i,name) ∧
      ∀ g : store_name → β, (∀ j, j ≠ name → g j = f j) →
      R (c - bytes_in_word * n2w n) (l.map g) =
        STAR (one (c - bytes_in_word * n2w (i+1), g name)) P := by
  induction l generalizing n with
  | nil => contradiction
  | cons a l ih =>
    have e : c - bytes_in_word * n2w n - bytes_in_word = c - bytes_in_word * n2w (n+1) := by
      simp [n2w, BitVec.ofNat_add, BitVec.mul_add, BitVec.sub_sub]
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    by_cases ha : a = name
    · subst a
      refine ⟨n,R (c - bytes_in_word * n2w (n+1)) (l.map f), by simp [INDEX_FIND],?_⟩
      intro g hg
      rw [List.map_cons, cons, e, List.map_congr_left (show ∀ j ∈ l, g j = f j from
        fun j hj => hg j (by intro h; subst j; contradiction))]
    · obtain ⟨i,P,h1,h2⟩ := ih (n+1) (by simpa [Ne.symm ha] using mem) nd
      refine ⟨i,STAR (one (c - bytes_in_word * n2w (n+1), f a)) P,
        by simp [INDEX_FIND,ha,h1],?_⟩
      intro g hg
      rw [List.map_cons,cons,e,h2 g hg,hg a ha,← assoc,comm (one (_,f a)),assoc]

theorem frame (A B C : set (set α)) : STAR (STAR A B) C = STAR B (STAR A C) := by
  rw [comm A B,assoc]

theorem storeFactor (R : word α → List (wordSem.word_loc α) → set (set (word α × wordSem.word_loc α)))
    (cons : ∀ a x xs, R a (x::xs) = STAR (one (a-bytes_in_word,x)) (R (a-bytes_in_word) xs))
    (c : word α) (name : store_name) (f : fmap store_name (wordSem.word_loc α))
    (aw : asm.arch_width) (hw : asm.arch_width_bits aw = dimindex α)
    (mem : name ∈ store_list) :
    ∃ P, R c (store_list.map (value f)) =
      STAR (one (word_add c (i2w (store_offset aw name)),value f name)) P ∧
      ∀ y, R c (store_list.map (value (FUPDATE f (name,y)))) =
        STAR (one (word_add c (i2w (store_offset aw name)),y)) P := by
  obtain ⟨i,P,hi,hP⟩ := factor R cons c name (value f) store_list 0 mem unique
  have addr : word_add c (i2w (store_offset aw name)) = c - bytes_in_word * n2w (i+1) := by
    have he : store_pos name = i+1 := by simp [store_pos,hi]
    rw [store_offset, he, word_offset, negNat]
    rw [← word_offset, offEq hw]
    simp [word_add,word_mul,BitVec.sub_eq_add_neg]
  have e : c - bytes_in_word * n2w 0 = c := by simp [n2w]
  rw [e] at hP
  rw [addr]
  refine ⟨P,hP _ (fun _ _ => rfl),?_⟩
  intro y
  rw [hP _ (by intro j hj; simp [value,look,hj])]
  simp [value,look]

end Aux.M20PartH
