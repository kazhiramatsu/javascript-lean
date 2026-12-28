import Test262RegExpEscapeLoopMethods

/-! The two traversals intentionally differ. String iteration sees
code points and constructs the RHS by codePointAt(0).toString(16).
split("") sees code units. Its actual dense result array is passed to
the generic forEach proof with the closed arrow callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeLoop
open Values (Text)
open Objects
open StringScripts (World getter)
open RegExpEscape (output Escaped escaped)
open ArrayCallback.Dense (ops request events executes)

def compare (input expected : Text) :=
  match output input with
  | some s => decide (s = expected)
  | none => false

theorem compared (ok : compare x y = true) : Escaped x y := by
  unfold compare at ok
  split at ok
  next s hit => cases of_decide_eq_true ok;exact escaped hit
  next => cases ok

theorem frame (call : Escaped x y) (h : World) :
    Objects.RegExpEscape.invoke h (.object 3) (.primitive (.text x)) = some (.normal y,h) :=
  Objects.RegExpEscape.invoke_iff.mpr ⟨call.2.2,rfl⟩

def hexCase (expected : Template) (x : Text) :=
  match base16 x with
  | some s => compare x (expected.fill s)
  | none => false

def pointCheck (expected : Template) (input : Text) :=
  (Strings.Iteration.split input).all (hexCase expected)

inductive PointChecks (expected : Template) : List Text → Prop where
  | nil : PointChecks expected []
  | cons : Radix16 x digits n → Escaped x (expected.fill digits) →
      PointChecks expected xs → PointChecks expected (x :: xs)

def ByPoint (expected : Template) (input : Text) :=
  ∃ xs, Strings.Iteration.Drains (.ready input) xs ∧ PointChecks expected xs

theorem points (ok : pointCheck t s = true) : ByPoint t s := by
  refine ⟨_,Strings.Iteration.drains s,?_⟩
  unfold pointCheck at ok
  generalize Strings.Iteration.split s = fs at ok ⊢
  induction fs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    unfold hexCase at first
    split at first
    next digits renderedDigits =>
      obtain ⟨n,h⟩ := rendered renderedDigits
      exact .cons h (compared first) (ih rest)
    next => cases first

structure Probe where
  input : Template
  expected : Template
  deriving Lean.ToExpr, Repr

def test (q : Probe) (s : Text) := compare (q.input.fill s) (q.expected.fill s)

def accepts (q : Probe) : Objects.Value → Bool
  | .primitive (.text s) => test q s
  | _ => false

def pieces (s : Text) := Strings.Splitting.split s (some []) (Strings.Splitting.limit none)
def entries (fields : List Text) := fields.map (fun s => Objects.Value.primitive (.text s))

def unitCheck (q : Probe) (s : Text) :=
  let xs := entries (pieces s)
  decide (xs.length ≤ Arrays.maxLength) && xs.all (accepts q)

inductive UnitChecks (q : Probe) (h : World) : List Text → Prop where
  | nil : UnitChecks q h []
  | cons : Escaped (q.input.fill x) (q.expected.fill x) →
      Objects.RegExpEscape.invoke h (.object 3) (.primitive (.text (q.input.fill x))) =
        some (.normal (q.expected.fill x),h) →
      UnitChecks q h xs → UnitChecks q h (x :: xs)

theorem checks (h : World) (ok : (entries fields).all (accepts q) = true) :
    UnitChecks q h fields := by
  induction fields with
  | nil => exact .nil
  | cons x xs ih =>
    change (test q x && (entries xs).all (accepts q)) = true at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have call := compared first
    exact .cons call (frame call h) (ih rest)

def Trace (q : Probe) (xs : List Objects.Value) :=
  ArrayCallback.Executes (ops getter 17 (accepts q)) (running xs) (request 16 17)
    ⟨.normal .undef,running xs,events 16 17 0 xs⟩

def ByUnit (q : Probe) (s : Text) :=
  ∃ parts, Strings.Splitting.Split s (some []) (Strings.Splitting.limit none) parts ∧
    Layout (entries parts) ∧ UnitChecks q (running (entries parts)) parts ∧
    Trace q (entries parts)

theorem units (ok : unitCheck q s = true) : ByUnit q s := by
  obtain ⟨bound,all⟩ := Bool.and_eq_true_iff.mp ok
  have fits := of_decide_eq_true bound
  have made := layout fits
  exact ⟨pieces s,Strings.Splitting.split_iff.mp rfl,made,checks _ all,
    executes getter 17 made.contents fits all⟩

end JsProof.Test262.RegExpEscapeLoop
