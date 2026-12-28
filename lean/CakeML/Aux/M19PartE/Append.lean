import CakeML.Aux.M19PartE.Word
open Classical HOL wordSem wordLang sptree
open dataSem (v v_to_list)
open data_to_word (config list_Seq shift_length AppendMainLoop_code AppendMainLoop_location
  AppendLenLoop_code AppendLenLoop_location real_addr)
open data_to_word_memoryProof
open data_to_word_assign_commonProof (word_bit_test_0 get_real_addr_lemma)
open backendProps (option_le)
open misc (good_dimindex fromList2)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {sp ts : Nat} {refs : spt (bvlSem.ref v)}
  {vars : List (v × word_loc α)} {z x : v} {xs : List v} {w : word α} {u : word_loc α}

theorem nilView (h : v_to_list z = some []) : ∃ stamp, z = v.Block stamp 0 [] := by
  rw [v_to_list.eq_def] at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    subst_vars
    exact ⟨_,rfl⟩
  · split at h <;> try contradiction
    split at h <;> cases h

theorem consView (h : v_to_list z = some (x::xs)) :
    ∃ stamp tail, z = v.Block stamp 0 [x,tail] ∧ v_to_list tail = some xs := by
  rw [v_to_list.eq_def] at h
  split at h <;> try contradiction
  · split at h <;> cases h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    subst_vars
    exact ⟨_,_,rfl,by assumption⟩

theorem listTest
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((z,u)::vars))
    (hl : v_to_list z = some xs) (hg : good_dimindex α) :
    ∃ w, u = Word w ∧ (w &&& n2w 1 = n2w 0) = (xs = []) ∧ (xs = [] → w = n2w 0) := by
  cases xs with
  | nil =>
    obtain ⟨stamp, rfl⟩ := nilView hl
    obtain ⟨w,rfl,he⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
    rw [if_pos ⟨rfl, by simp [backend_common.is_exn_tag]⟩] at he
    rw [he.1]
    refine ⟨_,rfl,?_,fun _ => rfl⟩
    simp [n2w]
  | cons x xs =>
    obtain ⟨stamp,tail,rfl,hx⟩ := consView hl
    obtain ⟨w,rfl,he⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
    rw [if_neg (by simp)] at he
    obtain ⟨_,_,_,hw,_⟩ := he
    refine ⟨_,rfl,?_,by simp⟩
    rw [BitVec.and_comm, word_bit_test_0]
    simp [word_bit,hw]

theorem widths (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain vars) :
    shift_length c < dimindex α ∧ asm.arch_width_bits c.arch_width = dimindex α := by
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := hm
  exact ⟨hh.2.2.2.2.2.2.1, hh.2.2.2.2.1⟩

theorem fields
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((z,Word w)::vars))
    (hl : v_to_list z = some (x::xs)) (hg : good_dimindex α) :
    ∃ stamp tail a wt,
      z = v.Block stamp 0 [x,tail] ∧ v_to_list tail = some xs ∧
      get_real_addr c t.store w = some a ∧ t.mdomain (a + bytes_in_word) ∧
      t.mdomain (a + n2w 2 * bytes_in_word) ∧ t.memory (a + n2w 2 * bytes_in_word) = Word wt ∧
      memory_rel c t.be ts refs sp t.store t.memory t.mdomain
        ((tail,Word wt)::(x,t.memory (a + bytes_in_word))::vars) := by
  obtain ⟨stamp,tail,rfl,hx⟩ := consView hl
  obtain ⟨_,a,_,hw,hr,d1,h1⟩ := memory_rel_El_any _ _ _ _ _ _ _ _ _ _ _ _ _ 0 ⟨hm,hg,by simp [LENGTH]⟩
  cases hw
  have he0 (a : word α) : word_add (word_add a bytes_in_word) (word_mul bytes_in_word (n2w 0)) =
      a + bytes_in_word := by
    simp [word_add,word_mul,n2w]
  rw [he0] at d1 h1
  have h2 := memory_rel_swap _ _ _ _ _ _ _ _ _ _ _ h1
  obtain ⟨_,a',_,hw,hr',d2,h3⟩ := memory_rel_El_any _ _ _ _ _ _ _ _ _ _ _ _ _ 1 ⟨h2,hg,by simp [LENGTH]⟩
  cases hw
  rw [hr] at hr'
  cases hr'
  have he1 (a : word α) : word_add (word_add a bytes_in_word) (word_mul bytes_in_word (n2w 1)) =
      a + n2w 2 * bytes_in_word := by
    change a + bytes_in_word + bytes_in_word * 1#(dimindex α) = a + 2#(dimindex α) * bytes_in_word
    rw [BitVec.mul_one, BitVec.two_mul, BitVec.add_assoc]
  rw [he1] at d2 h3
  have h4 := memory_rel_tl _ _ _ _ _ _ _ _ _ _ (memory_rel_swap _ _ _ _ _ _ _ _ _ _ _ h3)
  simp only [EL] at h4
  obtain ⟨wt, hw, _⟩ := listTest h4 hx hg
  rw [hw] at h4
  exact ⟨stamp,tail,a,wt,rfl,hx,hr,d1,d2,hw,h4⟩

theorem testOne {i : Nat} {p q : prog} (h : get_var i t = some (Word w)) :
    evaluate (.If .Test i (.Imm 1) p q,t) =
      if w &&& n2w 1 = n2w 0 then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate]
  simp only [h, get_var_imm, show (i2w 1 : word α) = n2w 1 from i2nat 1, word_cmp]
  split <;> simp_all

theorem lowerMax (x y : Option Nat) : option_le x (OPTION_MAP2 MAX x y) := by
  cases x <;> cases y <;> simp [OPTION_MAP2,MAX,option_le] <;> split <;> omega

theorem lenStep {k l1 l2 : Nat} {md : backend_common.metadata}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((z,Word w)::vars))
    (hl : v_to_list z = some (x::xs)) (hg : good_dimindex α)
    (h0 : get_var 0 t = some (Loc l1 l2)) (h2 : get_var 2 t = some (Word w))
    (h4 : get_var 4 t = some (Word (n2w (6*k))))
    (hc : lookup AppendLenLoop_location t.code = some (3,AppendLenLoop_code c,md))
    (ht : t.clock ≠ 0) :
    ∃ (tail : v) (wt : word α),
      v_to_list tail = some xs ∧
      memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((tail,Word wt)::vars) ∧
      checked (evaluate (AppendLenLoop_code c,t)) =
        checked (evaluate (AppendLenLoop_code c,
          enter AppendLenLoop_location [Loc l1 l2,Word wt,Word (n2w (6*(k+1)))] t)) := by
  obtain ⟨_, hw, hn, _⟩ := listTest hm hl hg
  cases hw
  obtain ⟨_, tail,a,wt,_,hx,hr,_,hd,he,hm'⟩ := fields hm hl hg
  refine ⟨tail,wt,hx,memory_rel_tl _ _ _ _ _ _ _ _ _ _
    (memory_rel_swap _ _ _ _ _ _ _ _ _ _ _ hm'), ?_⟩
  obtain ⟨hs,ha⟩ := widths hm
  have hreal := get_real_addr_lemma c 2 t w a ⟨hs,hg,ha,h2,hr⟩
  let u := set_var 2 (Word wt) t
  have gu : get_var 4 u = some (Word (n2w (6*k))) := by simp [u,getSet,h4]
  let y := set_var 4 (Word (n2w (6*(k+1)))) u
  have gy : get_vars [0,2,4] y = some [Loc l1 l2,Word wt,Word (n2w (6*(k+1)))] := by
    simp [y,u,get_vars,getSet,h0]
  have hn' : ¬w &&& n2w 1 = n2w 0 := by rw [hn]; simp
  have hadd : (n2w (6*k) : word α) + n2w 6 = n2w (6*(k+1)) := by
    rw [Nat.mul_succ, n2w, n2w, n2w, BitVec.ofNat_add]
  conv => lhs; arg 1; arg 1; arg 1; unfold AppendLenLoop_code
  rw [testOne h2, if_neg hn']
  simp only [list_Seq]
  erw [assignNext (load (plus hreal (byteMul t 2 ha)) hd), he,
    assignNext (plus (var gu) (constNat _ 6)), hadd, tailCall gy hc ht, checked_twice]
  rfl

theorem lenBounds {i : Nat} {sx : Option Nat}
    (h1 : option_le (peak t i) sx)
    (h2 : option_le sx (OPTION_MAP2 MAX (peak t i)
      (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) (lookup i t.stack_size)))) :
    option_le t.stack_max sx ∧ option_le sx (peak t i) := by
  rw [peak,maxIdem] at h2
  refine ⟨?_, h2⟩
  have h := lowerMax t.stack_max (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) (lookup i t.stack_size))
  change option_le t.stack_max (peak t i) at h
  generalize peak t i = b at h h1
  generalize t.stack_max = a at h ⊢
  cases a <;> cases b <;> cases sx <;> simp_all [option_le] <;> omega

theorem enterEq (t : state α γ ffi) (i : Nat) (args : List (word_loc α)) :
    enter i args t = {t with
      locals := fromList2 args, locals_size := lookup i t.stack_size, clock := t.clock-1,
      stack_max := peak t i} := by
  simp only [enter, call_env, dec_clock, peak, ← maxEq]

end
end Aux.M19PartE
