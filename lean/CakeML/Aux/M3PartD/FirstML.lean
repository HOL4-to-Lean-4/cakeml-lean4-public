import CakeML.Aux.M3PartD.Grammar

namespace Aux.M3PartD
set_option maxHeartbeats 2000000
open HOL grammar gram NTproperties tokens mlstring

theorem derives_append_right {G : grammar.grammar α β} {a b} (h : derives G a b) (xs) :
    derives G (a ++ xs) (b ++ xs) := by
  induction h with
  | refl => exact .refl _
  | step a b c hab _ ih =>
    obtain ⟨p,n,r,s,rfl,rfl,hd,hr⟩ := hab
    exact .step _ _ _ ⟨p,n,r,s++xs,by simp [List.append_assoc],by simp [List.append_assoc],hd,hr⟩ ih

theorem nonnullable_of_missing {G : grammar.grammar α β} {n} (t : α)
    (h : ¬ firstSet G [grammar.NT n,TOK t] t) : ¬ nullableNT G n := by
  intro hn
  exact h ⟨[],derives_append_right hn [TOK t]⟩

theorem grammar_fuel : FCARD cmlG.rules = 75 := by
  rw [FCARD,gramProps.cmlG_FDOM]
  apply Aux.CARD_eq _ _ _ (fun _ => Iff.rfl)
  decide

def evaluatesRules (F : List (symbol α β) → set α) (rs : set (List (symbol α β))) (tk : α) :=
  ∃ r, rs r ∧ F r tk

theorem rules_union (F : List (symbol α β) → set α) (p q tk) :
    evaluatesRules F (UNION p q) tk ↔ evaluatesRules F p tk ∨ evaluatesRules F q tk := by
  simp [evaluatesRules, UNION, or_and_right, exists_or]

theorem rules_insert (F : List (symbol α β) → set α) (r p tk) :
    evaluatesRules F (INSERT r p) tk ↔ F r tk ∨ evaluatesRules F p tk := by
  simp [evaluatesRules, INSERT, or_and_right, exists_or]

theorem rules_cons (F : List (symbol α β) → set α) (r rs tk) :
    evaluatesRules F (LIST_TO_SET (r::rs)) tk ↔ F r tk ∨ evaluatesRules F (LIST_TO_SET rs) tk := by
  simp [evaluatesRules, LIST_TO_SET, or_and_right, exists_or]

theorem rules_nil (F : List (symbol α β) → set α) (tk) :
    ¬ evaluatesRules F (LIST_TO_SET []) tk := by simp [evaluatesRules,LIST_TO_SET]

theorem rules_ex (F : List (symbol α β) → set α) (p : γ → List (symbol α β) → Prop) (tk) :
    evaluatesRules F (fun r => ∃ a, p a r) tk ↔ ∃ a, evaluatesRules F (p a) tk := by
  constructor
  · rintro ⟨r,⟨a,h⟩,hr⟩; exact ⟨a,r,h,hr⟩
  · rintro ⟨a,r,h,hr⟩; exact ⟨r,⟨a,h⟩,hr⟩

theorem rules_guard (F : List (symbol α β) → set α) (r t) (p : Prop) :
    evaluatesRules F (fun s => s = r ∧ p) t ↔ p ∧ F r t := by simp [evaluatesRules,and_assoc]

theorem rules_eq (F : List (symbol α β) → set α) (r t) :
    evaluatesRules F (fun s => s = r) t ↔ F r t := by simp [evaluatesRules]

theorem ml_tok {G : grammar.grammar α β} (k seen x xs t) :
    firstSetML.go G k seen (TOK x :: xs) t ↔ t = x := by
  rw [firstSetML.go]
  simp [INSERT,EMPTY]

theorem lookup_domain {G : grammar.grammar α β} {n} (h : FDOM G.rules n) :
    FLOOKUP G.rules n = some (FAPPLY G.rules n) := by
  cases he : G.rules.look n <;> simp_all [FDOM,FLOOKUP,FAPPLY]

theorem ml_expand {G : grammar.grammar α β} {n} (hd : FDOM G.rules n) (hn : ¬ nullableNT G n)
    {seen : set (inf β)} (hs : ¬seen n) (k xs t) :
    firstSetML.go G (k+1) seen (grammar.NT n :: xs) t ↔
    evaluatesRules (firstSetML.go G k (INSERT n seen)) (FAPPLY G.rules n) t := by
  rw [firstSetML.go]
  simp [lookup_domain hd,hn,hs,UNION,EMPTY,BIGUNION,IMAGE,evaluatesRules]
  constructor
  · rintro ⟨_,⟨r,rfl,hr⟩,ht⟩; exact ⟨r,hr,ht⟩
  · rintro ⟨r,hr,ht⟩; exact ⟨_,⟨r,rfl,hr⟩,ht⟩

theorem ml_seen {G : grammar.grammar α β} {n} (hd : FDOM G.rules n) (hn : ¬ nullableNT G n)
    {seen : set (inf β)} (hs : seen n) (k xs t) :
    ¬ firstSetML.go G k seen (grammar.NT n :: xs) t := by
  rw [firstSetML.go]
  cases k <;> simp [lookup_domain hd,hn,hs,UNION,EMPTY]

def allowed (sn : set gram.NT) : List MMLnonT → Prop
  | [] => True
  | n :: ns => ¬ sn (mkNT n) ∧ allowed sn ns

theorem in_grammar (n : MMLnonT) : FDOM cmlG.rules (mkNT n) := by
  rw [gramProps.cmlG_FDOM]
  unfold LIST_TO_SET
  cases n <;> simp [mkNT]

theorem nonnullable_nEtuple : ¬ nullableNT cmlG (mkNT nEtuple) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEtuple, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEtuple (k : Nat) (sn : set gram.NT) (fuel : 1 ≤ k)
    (ok : allowed sn [nEtuple]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEtuple :: rest) = firstSet cmlG [NN nEtuple] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEtuple) := by simp [allowed] at ok; exact ok
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEtuple) nonnullable_nEtuple hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, starts_nEtuple, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nUQConstructorName : ¬ nullableNT cmlG (mkNT nUQConstructorName) := by
  apply nonnullable_of_missing EndT
  simp [starts_nUQConstructorName, starts_nV, starts_nFQV, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nUQConstructorName (k : Nat) (sn : set gram.NT) (fuel : 1 ≤ k)
    (ok : allowed sn [nUQConstructorName]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nUQConstructorName :: rest) = firstSet cmlG [NN nUQConstructorName] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nUQConstructorName) := by simp [allowed] at ok; exact ok
    funext tk
    apply propext
    rw [ml_expand (in_grammar nUQConstructorName) nonnullable_nUQConstructorName hn, gramProps.cmlG_applied.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, starts_nUQConstructorName, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nConstructorName : ¬ nullableNT cmlG (mkNT nConstructorName) := by
  apply nonnullable_of_missing EndT
  simp [starts_nConstructorName, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nConstructorName (k : Nat) (sn : set gram.NT) (fuel : 2 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nConstructorName :: rest) = firstSet cmlG [NN nConstructorName] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nConstructorName) := by simp [allowed] at ok; exact by grind only
    have hnUQConstructorName := computes_nUQConstructorName k (INSERT (mkNT nConstructorName) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nConstructorName) nonnullable_nConstructorName hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnUQConstructorName, starts_nConstructorName, starts_nUQConstructorName, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nV : ¬ nullableNT cmlG (mkNT nV) := by
  apply nonnullable_of_missing EndT
  simp [starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nV (k : Nat) (sn : set gram.NT) (fuel : 1 ≤ k)
    (ok : allowed sn [nV]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nV :: rest) = firstSet cmlG [NN nV] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nV) := by simp [allowed] at ok; exact ok
    funext tk
    apply propext
    rw [ml_expand (in_grammar nV) nonnullable_nV hn, gramProps.cmlG_applied.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, starts_nV, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nFQV : ¬ nullableNT cmlG (mkNT nFQV) := by
  apply nonnullable_of_missing EndT
  simp [starts_nFQV, starts_nV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nFQV (k : Nat) (sn : set gram.NT) (fuel : 2 ≤ k)
    (ok : allowed sn [nFQV, nV]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nFQV :: rest) = firstSet cmlG [NN nFQV] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nFQV) := by simp [allowed] at ok; exact by grind only
    have hnV := computes_nV k (INSERT (mkNT nFQV) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nFQV) nonnullable_nFQV hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnV, starts_nFQV, starts_nV, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEliteral : ¬ nullableNT cmlG (mkNT nEliteral) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEliteral, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEliteral (k : Nat) (sn : set gram.NT) (fuel : 1 ≤ k)
    (ok : allowed sn [nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEliteral :: rest) = firstSet cmlG [NN nEliteral] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEliteral) := by simp [allowed] at ok; exact ok
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEliteral) nonnullable_nEliteral hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, starts_nEliteral, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEbase : ¬ nullableNT cmlG (mkNT nEbase) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEbase, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEbase (k : Nat) (sn : set gram.NT) (fuel : 3 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEbase :: rest) = firstSet cmlG [NN nEbase] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEbase) := by simp [allowed] at ok; exact by grind only
    have hnFQV := computes_nFQV k (INSERT (mkNT nEbase) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have hnConstructorName := computes_nConstructorName k (INSERT (mkNT nEbase) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have hnEliteral := computes_nEliteral k (INSERT (mkNT nEbase) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEbase) nonnullable_nEbase hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    by_cases ht : sn (mkNT nEtuple)
    · have hnEtuple := ml_seen (in_grammar nEtuple) nonnullable_nEtuple
        (seen := INSERT (mkNT nEbase) sn) (Or.inr ht) k
      simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
        rules_eq, ml_tok, hnFQV, hnConstructorName, hnEliteral, hnEtuple, starts_nEbase, starts_nEtuple, UNION, LIST_TO_SET, INSERT, mem_list_set,
        List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
      try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
      try grind only
    · have hnEtuple := computes_nEtuple k (INSERT (mkNT nEbase) sn) (by omega) (by simp [allowed,INSERT,mkNT] at ht ⊢; exact ht)
      simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
        rules_eq, ml_tok, hnFQV, hnConstructorName, hnEliteral, hnEtuple, starts_nEbase, starts_nEtuple, UNION, LIST_TO_SET, INSERT, mem_list_set,
        List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
      try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
      try grind only

theorem nonnullable_nEapp : ¬ nullableNT cmlG (mkNT nEapp) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEapp, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEapp (k : Nat) (sn : set gram.NT) (fuel : 4 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEapp :: rest) = firstSet cmlG [NN nEapp] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEapp) := by simp [allowed] at ok; exact by grind only
    have hnEbase := computes_nEbase k (INSERT (mkNT nEapp) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nEapp) nonnullable_nEapp (seen := INSERT (mkNT nEapp) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEapp) nonnullable_nEapp hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEbase, blocked, starts_nEapp, starts_nEbase, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEmult : ¬ nullableNT cmlG (mkNT nEmult) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEmult, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEmult (k : Nat) (sn : set gram.NT) (fuel : 5 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEmult :: rest) = firstSet cmlG [NN nEmult] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEmult) := by simp [allowed] at ok; exact by grind only
    have hnEapp := computes_nEapp k (INSERT (mkNT nEmult) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nEmult) nonnullable_nEmult (seen := INSERT (mkNT nEmult) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEmult) nonnullable_nEmult hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEapp, blocked, starts_nEmult, starts_nEapp, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEadd : ¬ nullableNT cmlG (mkNT nEadd) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEadd, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEadd (k : Nat) (sn : set gram.NT) (fuel : 6 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEadd :: rest) = firstSet cmlG [NN nEadd] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEadd) := by simp [allowed] at ok; exact by grind only
    have hnEmult := computes_nEmult k (INSERT (mkNT nEadd) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nEadd) nonnullable_nEadd (seen := INSERT (mkNT nEadd) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEadd) nonnullable_nEadd hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEmult, blocked, starts_nEadd, starts_nEmult, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nElistop : ¬ nullableNT cmlG (mkNT nElistop) := by
  apply nonnullable_of_missing EndT
  simp [starts_nElistop, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nElistop (k : Nat) (sn : set gram.NT) (fuel : 7 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nElistop :: rest) = firstSet cmlG [NN nElistop] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nElistop) := by simp [allowed] at ok; exact by grind only
    have hnEadd := computes_nEadd k (INSERT (mkNT nElistop) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nElistop) nonnullable_nElistop hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEadd, starts_nElistop, starts_nEadd, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nErel : ¬ nullableNT cmlG (mkNT nErel) := by
  apply nonnullable_of_missing EndT
  simp [starts_nErel, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nErel (k : Nat) (sn : set gram.NT) (fuel : 8 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nErel :: rest) = firstSet cmlG [NN nErel] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nErel) := by simp [allowed] at ok; exact by grind only
    have hnElistop := computes_nElistop k (INSERT (mkNT nErel) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nErel) nonnullable_nErel (seen := INSERT (mkNT nErel) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nErel) nonnullable_nErel hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnElistop, blocked, starts_nErel, starts_nElistop, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEcomp : ¬ nullableNT cmlG (mkNT nEcomp) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEcomp, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEcomp (k : Nat) (sn : set gram.NT) (fuel : 9 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEcomp :: rest) = firstSet cmlG [NN nEcomp] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEcomp) := by simp [allowed] at ok; exact by grind only
    have hnErel := computes_nErel k (INSERT (mkNT nEcomp) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nEcomp) nonnullable_nEcomp (seen := INSERT (mkNT nEcomp) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEcomp) nonnullable_nEcomp hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnErel, blocked, starts_nEcomp, starts_nErel, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEbefore : ¬ nullableNT cmlG (mkNT nEbefore) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEbefore, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEbefore (k : Nat) (sn : set gram.NT) (fuel : 10 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nEbefore, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEbefore :: rest) = firstSet cmlG [NN nEbefore] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEbefore) := by simp [allowed] at ok; exact by grind only
    have hnEcomp := computes_nEcomp k (INSERT (mkNT nEbefore) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nEbefore) nonnullable_nEbefore (seen := INSERT (mkNT nEbefore) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEbefore) nonnullable_nEbefore hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEcomp, blocked, starts_nEbefore, starts_nEcomp, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEtyped : ¬ nullableNT cmlG (mkNT nEtyped) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEtyped, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEtyped (k : Nat) (sn : set gram.NT) (fuel : 11 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nEbefore, nEtyped, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEtyped :: rest) = firstSet cmlG [NN nEtyped] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEtyped) := by simp [allowed] at ok; exact by grind only
    have hnEbefore := computes_nEbefore k (INSERT (mkNT nEtyped) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEtyped) nonnullable_nEtyped hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEbefore, starts_nEtyped, starts_nEbefore, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nElogicAND : ¬ nullableNT cmlG (mkNT nElogicAND) := by
  apply nonnullable_of_missing EndT
  simp [starts_nElogicAND, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nElogicAND (k : Nat) (sn : set gram.NT) (fuel : 12 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nEbefore, nEtyped, nElogicAND, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nElogicAND :: rest) = firstSet cmlG [NN nElogicAND] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nElogicAND) := by simp [allowed] at ok; exact by grind only
    have hnEtyped := computes_nEtyped k (INSERT (mkNT nElogicAND) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nElogicAND) nonnullable_nElogicAND (seen := INSERT (mkNT nElogicAND) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nElogicAND) nonnullable_nElogicAND hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEtyped, blocked, starts_nElogicAND, starts_nEtyped, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nElogicOR : ¬ nullableNT cmlG (mkNT nElogicOR) := by
  apply nonnullable_of_missing EndT
  simp [starts_nElogicOR, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nElogicOR (k : Nat) (sn : set gram.NT) (fuel : 13 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nEbefore, nEtyped, nElogicAND, nElogicOR, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nElogicOR :: rest) = firstSet cmlG [NN nElogicOR] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nElogicOR) := by simp [allowed] at ok; exact by grind only
    have hnElogicAND := computes_nElogicAND k (INSERT (mkNT nElogicOR) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nElogicOR) nonnullable_nElogicOR (seen := INSERT (mkNT nElogicOR) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nElogicOR) nonnullable_nElogicOR hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnElogicAND, blocked, starts_nElogicOR, starts_nElogicAND, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nEhandle : ¬ nullableNT cmlG (mkNT nEhandle) := by
  apply nonnullable_of_missing EndT
  simp [starts_nEhandle, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nEhandle (k : Nat) (sn : set gram.NT) (fuel : 14 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nEbefore, nEtyped, nElogicAND, nElogicOR, nEhandle, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nEhandle :: rest) = firstSet cmlG [NN nEhandle] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nEhandle) := by simp [allowed] at ok; exact by grind only
    have hnElogicOR := computes_nElogicOR k (INSERT (mkNT nEhandle) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nEhandle) nonnullable_nEhandle hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnElogicOR, starts_nEhandle, starts_nElogicOR, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nE : ¬ nullableNT cmlG (mkNT nE) := by
  apply nonnullable_of_missing EndT
  simp [starts_nE, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nE (k : Nat) (sn : set gram.NT) (fuel : 15 ≤ k)
    (ok : allowed sn [nConstructorName, nUQConstructorName, nEbase, nFQV, nV, nEapp, nEmult, nEadd, nErel, nEcomp, nEbefore, nEtyped, nElogicAND, nElogicOR, nEhandle, nE, nElistop, nEliteral]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nE :: rest) = firstSet cmlG [NN nE] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nE) := by simp [allowed] at ok; exact by grind only
    have hnEhandle := computes_nEhandle k (INSERT (mkNT nE) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nE) nonnullable_nE hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnEhandle, starts_nE, starts_nEhandle, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nPtuple : ¬ nullableNT cmlG (mkNT nPtuple) := by
  apply nonnullable_of_missing EndT
  simp [starts_nPtuple, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nPtuple (k : Nat) (sn : set gram.NT) (fuel : 1 ≤ k)
    (ok : allowed sn [nPtuple]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nPtuple :: rest) = firstSet cmlG [NN nPtuple] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nPtuple) := by simp [allowed] at ok; exact ok
    funext tk
    apply propext
    rw [ml_expand (in_grammar nPtuple) nonnullable_nPtuple hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, starts_nPtuple, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nPbase : ¬ nullableNT cmlG (mkNT nPbase) := by
  apply nonnullable_of_missing EndT
  simp [starts_nPbase, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, UNION, LIST_TO_SET]

theorem computes_nPbase (k : Nat) (sn : set gram.NT) (fuel : 3 ≤ k)
    (ok : allowed sn [nPbase, nV, nConstructorName, nUQConstructorName, nPtuple]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nPbase :: rest) = firstSet cmlG [NN nPbase] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nPbase) := by simp [allowed] at ok; exact by grind only
    have hnPtuple := computes_nPtuple k (INSERT (mkNT nPbase) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have hnConstructorName := computes_nConstructorName k (INSERT (mkNT nPbase) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have hnV := computes_nV k (INSERT (mkNT nPbase) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nPbase) nonnullable_nPbase hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnPtuple, hnConstructorName, hnV, starts_nPbase, starts_nPtuple, starts_nConstructorName, starts_nV, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nPConApp : ¬ nullableNT cmlG (mkNT nPConApp) := by
  apply nonnullable_of_missing EndT
  simp [starts_nPConApp, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nPConApp (k : Nat) (sn : set gram.NT) (fuel : 3 ≤ k)
    (ok : allowed sn [nConstructorName, nPConApp, nUQConstructorName]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nPConApp :: rest) = firstSet cmlG [NN nPConApp] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nPConApp) := by simp [allowed] at ok; exact by grind only
    have hnConstructorName := computes_nConstructorName k (INSERT (mkNT nPConApp) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have blocked := ml_seen (in_grammar nPConApp) nonnullable_nPConApp (seen := INSERT (mkNT nPConApp) sn) (Or.inl rfl) k
    funext tk
    apply propext
    rw [ml_expand (in_grammar nPConApp) nonnullable_nPConApp hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnConstructorName, blocked, starts_nPConApp, starts_nConstructorName, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nPapp : ¬ nullableNT cmlG (mkNT nPapp) := by
  apply nonnullable_of_missing EndT
  simp [starts_nPapp, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nPapp (k : Nat) (sn : set gram.NT) (fuel : 4 ≤ k)
    (ok : allowed sn [nPbase, nV, nConstructorName, nUQConstructorName, nPtuple, nPapp, nPConApp]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nPapp :: rest) = firstSet cmlG [NN nPapp] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nPapp) := by simp [allowed] at ok; exact by grind only
    have hnPConApp := computes_nPConApp k (INSERT (mkNT nPapp) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have hnPbase := computes_nPbase k (INSERT (mkNT nPapp) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nPapp) nonnullable_nPapp hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnPConApp, hnPbase, starts_nPapp, starts_nPConApp, starts_nPbase, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nPcons : ¬ nullableNT cmlG (mkNT nPcons) := by
  apply nonnullable_of_missing EndT
  simp [starts_nPcons, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nPcons (k : Nat) (sn : set gram.NT) (fuel : 5 ≤ k)
    (ok : allowed sn [nPbase, nV, nConstructorName, nUQConstructorName, nPtuple, nPapp, nPcons, nPConApp]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nPcons :: rest) = firstSet cmlG [NN nPcons] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nPcons) := by simp [allowed] at ok; exact by grind only
    have hnPapp := computes_nPapp k (INSERT (mkNT nPcons) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nPcons) nonnullable_nPcons hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnPapp, starts_nPcons, starts_nPapp, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

theorem nonnullable_nPas : ¬ nullableNT cmlG (mkNT nPas) := by
  apply nonnullable_of_missing EndT
  simp [starts_nPas, starts_nV, starts_nFQV, starts_nUQConstructorName, starts_nConstructorName, starts_nEliteral, starts_nEbase, starts_nPbase, UNION, LIST_TO_SET]

theorem computes_nPas (k : Nat) (sn : set gram.NT) (fuel : 6 ≤ k)
    (ok : allowed sn [nPbase, nV, nConstructorName, nUQConstructorName, nPtuple, nPapp, nPcons, nPConApp, nPas]) (rest : List (symbol token MMLnonT)) :
    firstSetML.go cmlG k sn (NN nPas :: rest) = firstSet cmlG [NN nPas] := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : ¬sn (mkNT nPas) := by simp [allowed] at ok; exact by grind only
    have hnV := computes_nV k (INSERT (mkNT nPas) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    have hnPcons := computes_nPcons k (INSERT (mkNT nPas) sn) (by omega) (by
      simp_all [allowed, INSERT, mkNT])
    funext tk
    apply propext
    rw [ml_expand (in_grammar nPas) nonnullable_nPas hn, gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [rules_union, rules_cons, rules_nil, rules_insert, rules_guard, rules_ex,
      rules_eq, ml_tok, hnV, hnPcons, starts_nPas, starts_nV, starts_nPcons, starts_nPbase, UNION, LIST_TO_SET, INSERT, mem_list_set,
      List.mem_cons, List.not_mem_nil, or_false, false_or, and_true, true_and]
    try simp [and_comm, and_left_comm, and_assoc, or_comm, or_left_comm, or_assoc, not_or]
    try grind only

end Aux.M3PartD
