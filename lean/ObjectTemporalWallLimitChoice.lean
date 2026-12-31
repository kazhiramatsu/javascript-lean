import ObjectTemporalWallLimitBounds

/-!
For the pinned draft, nonempty candidates fail range validation. A rejected gap throws immediately. Other gap policies require a pair of valid neighboring times. Record the missing precondition separately from the guarded interpretation used by the proposal polyfill. Only states beyond both one-day margins are classified.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.WallLimit
open Values (Number Text)

inductive Policy where
  | compatible | earlier | later | reject
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Outcome where
  | range
  | needsNeighbors
  | continue
  deriving Repr, DecidableEq

def candidates (w : Int) (ns : List Int) := ∀ n ∈ ns, Near w n

def draft (p : Policy) (ns : List Int) : Outcome :=
  match ns with
  | [] => if p = .reject then .range else .needsNeighbors
  | n::_ => if validInstant n then .continue else .range

-- Only the entry checks in the polyfill are needed. A successful pair
-- would require the rest of the gap algorithm and is left open here.
def guarded (w : Int) (p : Policy) (ns : List Int) : Outcome :=
  match draft p ns with
  | .needsNeighbors =>
    if validInstant (w - nsPerDay) && validInstant (w + nsPerDay) then .continue else .range
  | other => other

def returns (w : Int) (n : Int) :=
  validInstant n = true ∧ ∃ shifted, Near w shifted ∧ Near shifted n

variable {w n : Int} {ns : List Int} {p : Policy}

theorem impossible (far : Beyond w) (n : Int) : ¬returns w n := by
  rintro ⟨ok,s,one,two⟩
  rw [outside far one two] at ok
  cases ok

theorem someCandidate (far : Beyond w) (h : candidates w (n::ns)) (p : Policy) :
    draft p (n::ns) = .range := by
  rw [draft,invalid far (h n (.head _))]
  rfl

theorem gap (far : Beyond w) (policy : p ≠ .reject) :
    draft p [] = .needsNeighbors ∧ ¬Neighbors w := by
  rw [draft,ite_eq_right policy]
  exact ⟨rfl,absent far⟩

theorem before (far : Beyond w) : validInstant (w - nsPerDay) = false :=
  invalid far (offset (by decide) (Int.le_refl nsPerDay) w)

theorem every (far : Beyond w) (h : candidates w ns) (p : Policy) :
    guarded w p ns = .range := by
  unfold guarded
  cases ns with
  | cons n ns => rw [someCandidate far h]
  | nil =>
    cases p <;> first | rfl | (change (if validInstant (w - nsPerDay) && validInstant (w + nsPerDay) then Outcome.continue else .range) = .range; rw [before far]; rfl)

structure Boundary (w : Int) : Prop where
  outside : Beyond w
  validResult : ∀ n, ¬returns w n
  ordinary : ∀ n ns, candidates w (n::ns) → ∀ p, draft p (n::ns) = .range
  reject : draft .reject [] = .range
  unresolved : ∀ p, p ≠ .reject → draft p [] = .needsNeighbors ∧ ¬Neighbors w
  guard : ∀ ns, candidates w ns → ∀ p, guarded w p ns = .range

theorem boundary (far : Beyond w) : Boundary w :=
  ⟨far,impossible far,fun _ _ h => someCandidate far h,rfl,fun _ => gap far,fun _ => every far⟩

end JsProof.Objects.Temporal.WallLimit
