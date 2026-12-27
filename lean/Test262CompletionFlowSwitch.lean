import Test262CompletionFlowActions

/-!
CaseBlockEvaluation on literal selectors. In particular a default
before a later matching case is skipped. On fall-through every remaining
clause contributes its nonempty payload until an abrupt completion.
The grammar excludes NaN, signed zeros and effectful selectors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

abbrev Clause (α : Type) := Option Scalar × α
variable {α : Type}

/-- The only selectors are pure primitive literals. A successful
search returns the *entire suffix* beginning at the matching key.
An empty suffix is a miss. Default has a separate marker. -/
def fromKey (key : Option Scalar) : List (Clause α) → List (Clause α)
  | [] => []
  | x :: xs => if x.1 = key then x :: xs else fromKey key xs

def chooseCases (v : Scalar) (cs : List (Clause α)) : List (Clause α) :=
  match fromKey (some v) cs with
  | [] => fromKey none cs
  | x :: xs => x :: xs

theorem ignore_prefix {key : Option Scalar} {xs : List (Clause α)}
    (ne : ∀ x ∈ xs, x.1 ≠ key) (ys : List (Clause α)) :
    fromKey key (xs ++ ys) = fromKey key ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,fromKey,ite_eq_right (ne _ (.head _))]
    exact ih fun _ h => ne _ (.tail _ h)

theorem no_key {key : Option Scalar} {xs : List (Clause α)}
    (ne : ∀ x ∈ xs, x.1 ≠ key) : fromKey key xs = [] := by
  have h := ignore_prefix ne []
  rw [List.append_nil] at h
  exact h

theorem first_key {v : Scalar} {xs : List (Clause α)}
    (ne : ∀ x ∈ xs, x.1 ≠ some v) (b : α) (tail : List (Clause α)) :
    chooseCases v (xs ++ (some v,b) :: tail) = (some v,b) :: tail := by
  rw [chooseCases,ignore_prefix ne,fromKey,ite_eq_left rfl]

theorem chooses_default {v : Scalar} {xs tail : List (Clause α)} {b : α}
    (first : ∀ x ∈ xs, x.1 ≠ none)
    (miss : ∀ x ∈ xs ++ (none,b) :: tail, x.1 ≠ some v) :
    chooseCases v (xs ++ (none,b) :: tail) = (none,b) :: tail := by
  rw [chooseCases,no_key miss]
  dsimp only
  rw [ignore_prefix first,fromKey,ite_eq_left rfl]

def clause (eval : α → Action) (x : Clause α) : Action := fun s =>
  eval x.2 (s.emit (.branch x.1))

def dispatch (eval : α → Action) (v : Scalar) (cs : List (Clause α)) : Action :=
  fun s => do
    let (r,t) ← sequence (clause eval) (chooseCases v cs) s
    return (r.withUndefined.finishBreak,t)

theorem miss_all (eval : α → Action) {v : Scalar} {cs : List (Clause α)}
    (miss : ∀ x ∈ cs, x.1 ≠ some v) (noDefault : ∀ x ∈ cs, x.1 ≠ none) (s : State) :
    dispatch eval v cs s = some (undefined,s) := by
  rw [dispatch,chooseCases,no_key miss,no_key noDefault]
  rfl

theorem dispatch_iff {eval : α → Action} {v cs s r t} :
    dispatch eval v cs s = some (r,t) ↔
    ∃ c, Listed (clause eval) (chooseCases v cs) s c t ∧ r = c.withUndefined.finishBreak := by
  rw [dispatch]
  constructor
  · intro h
    obtain ⟨⟨x,u⟩,steps,h⟩ := unpack h
    cases h
    exact ⟨x,sequence_iff.mp steps,rfl⟩
  · rintro ⟨c,body,rfl⟩
    exact repack body.replay rfl

theorem fallthrough {eval : α → Action} {v : Scalar} {cs : List (Clause α)}
    {selected remaining : List (Clause α)} {s c u r t}
    (path : chooseCases v cs = selected ++ remaining)
    (before : Listed (clause eval) selected s c u) (normal : c.kind = .normal)
    (after : Listed (clause eval) remaining u r t) :
    dispatch eval v cs s = some ((append c r).withUndefined.finishBreak,t) := by
  apply dispatch_iff.mpr
  rw [path]
  exact ⟨_,appended before normal after,rfl⟩

theorem ends_early {eval : α → Action} {v : Scalar} {cs : List (Clause α)}
    {selected remaining : List (Clause α)} {s c t}
    (path : chooseCases v cs = selected ++ remaining)
    (before : Listed (clause eval) selected s c t) (exit : c.kind ≠ .normal) :
    dispatch eval v cs s = some (c.withUndefined.finishBreak,t) := by
  apply dispatch_iff.mpr
  rw [path]
  exact ⟨_,cutShort before exit remaining,rfl⟩

end JsProof.Test262.Completions.Flow
