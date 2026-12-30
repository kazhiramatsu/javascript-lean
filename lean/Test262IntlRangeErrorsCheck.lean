import Test262IntlRangeErrorsArguments

/-!
Compress range failures to three observable classes. A successful
conversion carries one bit for the later range test. Keep the first
abrupt conversion, regardless of either bit, and propagate its heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Objects.Intl.Endpoints
open Scene (V Store Clock Stable ops rangeId)

inductive Failure where
  | typeError | rangeError | marker
  deriving Repr, Lean.ToExpr, DecidableEq

def Failure.out (h : Store) : Failure → Outcome Unit Pair
  | .typeError => (.typeError,h)
  | .rangeError => raise rangeId h
  | .marker => Scene.thrown h

def Failure.after (e : Failure) (h : Store) := (e.out h).2

variable {h : Store} {m : Method} {a b : Term} {e : Failure}

theorem Failure.stable (e : Failure) (live : Stable h) : Stable (e.after h) := by
  cases e with
  | typeError => exact live
  | rangeError | marker => exact live.pushed _

theorem Failure.distinct {x y : Failure} (eq : x.out h = y.out h) : x = y := by
  have separate : Failure.marker.out h ≠ Failure.rangeError.out h := by
    intro both
    have same := congrArg (fun t => t.2.node h.nodes.length) both
    change (h.allocate Scene.marker).2.node (h.allocate Scene.marker).1 =
      (h.allocate {prototype:=some rangeId}).2.node (h.allocate {prototype:=some rangeId}).1 at same
    rw [Heap.node_allocate,Heap.node_allocate] at same
    cases same
  cases x <;> cases y <;> first | rfl | exact (separate eq).elim | exact (separate eq.symm).elim | cases eq

def afterFirst (m : Method) (b : Term) (bad : Bool) : Option Failure := do
  match ← b.plan m with
  | .typeError => some .typeError
  | .marker => some .marker
  | .success later => if bad || later then some .rangeError else none

def evaluate (m : Method) (a b : Term) : Option Failure := do
  if a = undef ∨ b = undef then return .typeError
  match ← a.plan m with
  | .typeError => some .typeError
  | .marker => some .marker
  | .success bad => afterFirst m b bad

def TrialSteps (m : Method) (clock : Clock) (supply : Nat) (h : Store)
    (a b : Term) (e : Failure) :=
  Steps m (ops clock) rangeId h (Term.value clock supply a) (Term.value clock (supply+1) b)
    (e.out h)

theorem later {clock : Clock} {supply x} (live : Stable h)
    (active : missing (Term.value clock supply a) (Term.value clock (supply+1) b) = false)
    (left : Converted m (ops clock) h (Term.value clock supply a) (.normal x,h))
    (ok : afterFirst m b x.bad = some e) : TrialSteps m clock supply h a b e := by
  rw [afterFirst] at ok
  cases r : b.plan m with
  | none => rw [r] at ok; cases ok
  | some act =>
    have q := accurate clock (supply+1) live r
    rw [r] at ok
    cases act with
    | typeError => cases ok; exact .rightType active left q
    | marker => cases ok; exact .rightThrow active left q
    | success bad =>
      obtain ⟨y,right,eq⟩ := q
      change (if x.bad || bad then some Failure.rangeError else none) = some e at ok
      split at ok
      next failed =>
        cases ok
        have done := Steps.values (p:=rangeId) active left right
        rw [Bool.or_eq_true] at failed
        rcases failed with early | late
        · rw [first_bad early] at done; exact done
        · rw [other_bad (eq.trans late)] at done; exact done
      next => cases ok

theorem checked (clock : Clock) (supply : Nat) (live : Stable h)
    (ok : evaluate m a b = some e) : TrialSteps m clock supply h a b e := by
  rw [evaluate] at ok
  by_cases omitted : a = undef ∨ b = undef
  · rw [ite_eq_left omitted] at ok
    cases ok
    exact .missing (omitted.imp ((absent_iff ..).mpr) ((absent_iff ..).mpr))
  rw [ite_eq_right omitted] at ok
  have active : missing (Term.value clock supply a) (Term.value clock (supply+1) b) = false := by
    apply decide_eq_false
    exact fun bad => omitted (bad.imp ((absent_iff ..).mp) ((absent_iff ..).mp))
  cases r : a.plan m with
  | none => rw [r] at ok; cases ok
  | some act =>
    have p := accurate clock supply live r
    rw [r] at ok
    cases act with
    | typeError => cases ok; exact .leftType active p
    | marker => cases ok; exact .leftThrow active p
    | success bad =>
      obtain ⟨x,left,eq⟩ := p
      subst bad
      exact later live active left ok

theorem excludes {clock supply wrong} (ok : TrialSteps m clock supply h a b e)
    (other : wrong ≠ e) : ¬ TrialSteps m clock supply h a b wrong :=
  fun bad => other (Failure.distinct (unique bad ok))

end JsProof.Test262.IntlRangeErrors
