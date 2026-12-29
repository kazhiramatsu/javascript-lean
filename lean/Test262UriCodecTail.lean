import Test262UriCodecOctet

/-!
Continuation bytes must be escaped and lie in 80–BF. The relation and its evaluator preserve the untouched input suffix and exact octet width.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriCodec
open JsProof.Values

/-- Parse a prescribed number of percent-encoded continuation bytes.
Failure means either malformed percent syntax or invalid UTF-8. -/
def pull : Nat → Nat → Text → Option (Nat × Text)
  | 0,v,s => some (v,s)
  | n+1,v,37::a::b::s => do
      let u ← octet a b
      if 128 ≤ u ∧ u < 192 then pull n (v*64+(u-128)) s else none
  | _+1,_,_ => none

inductive Pull : Nat → Nat → Text → Nat → Text → Prop where
  | done : Pull 0 v s v s
  | next (read : octet a b = some u) (valid : 128 ≤ u ∧ u < 192)
      (more : Pull n (v*64+(u-128)) s cp rest) : Pull (n+1) v (37::a::b::s) cp rest

theorem Pull.eval (ok : Pull n v s cp rest) : pull n v s = some (cp,rest) := by
  induction ok with
  | done => rfl
  | next read valid _ ih =>
    rw [pull,read]
    exact (ite_eq_left valid).trans ih

theorem pull_iff : pull n v s = some (cp,rest) ↔ Pull n v s cp rest := by
  refine ⟨?_,Pull.eval⟩
  induction n generalizing s v with
  | zero =>
    intro eq
    cases eq
    exact .done
  | succ n ih =>
    intro ok
    cases s with
    | nil => cases ok
    | cons tag xs =>
      by_cases same : tag = 37
      · subst tag
        cases xs with
        | nil => cases ok
        | cons a rest =>
          cases rest with
          | nil => cases ok
          | cons b tail =>
            rw [pull] at ok
            cases h : octet a b with
            | none => rw [h] at ok; cases ok
            | some u =>
              rw [h] at ok
              change (if 128 ≤ u ∧ u < 192 then pull n (v*64+(u-128)) tail else none) = _ at ok
              split at ok
              next valid => exact .next h valid (ih ok)
              next => cases ok
      · rw [pull] at ok
        · cases ok
        · intro a b s e
          exact same (List.cons.inj e).1

theorem Pull.width (ok : Pull n v s cp rest) : s.length = rest.length+n*3 := by
  induction ok with
  | done => rfl
  | next _ _ _ ih => rw [List.length_cons,List.length_cons,List.length_cons,ih,Nat.succ_mul,
      ← Nat.add_assoc]

theorem Pull.suffix (ok : Pull n v s cp rest) :
    ∃ front, s = front ++ rest ∧ front.length = n*3 := by
  induction ok with
  | done => exact ⟨[],rfl,rfl⟩
  | @next a b u n v tail _ _ _ _ _ ih =>
    obtain ⟨front,eq,len⟩ := ih
    refine ⟨37::a::b::front,by rw [eq];rfl,?_⟩
    rw [List.length_cons,List.length_cons,List.length_cons,len,Nat.succ_mul]

theorem pull_progress (ok : pull n v s = some x) : x.2.length ≤ s.length := by
  cases x with
  | mk cp r =>
    rw [(pull_iff.mp ok).width]
    exact Nat.le_add_right ..

theorem pull_reject (bad : octet a b = none) :
    pull (n+1) v (37::a::b::tail) = none := by rw [pull,bad];rfl

theorem pull_invalid (hit : octet a b = some u) (bad : ¬(128 ≤ u ∧ u < 192)) :
    pull (n+1) v (37::a::b::tail) = none := by
  rw [pull,hit]
  exact ite_eq_right bad

theorem pull_next (hit : octet a b = some u) (good : 128 ≤ u ∧ u < 192) :
    pull (n+1) v (37::a::b::s) = pull n (v*64+(u-128)) s := by
  rw [pull,hit]
  exact ite_eq_left good

end JsProof.Test262.UriCodec
