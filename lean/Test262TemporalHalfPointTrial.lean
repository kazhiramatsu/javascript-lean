import Test262TemporalHalfPointTotal

/-!
Turn the two literal mode arrays into property reads on two fresh arrays.
Each iteration binds its actual string and executes one rounded call. Check
all nine modes across the arrays, including the parity-sensitive tie.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
variable {S : Type} {w t v z : World S} {i j k l fn g : ObjectId} {r : Realm}
  {a b : Point} {q : Nat} {u : Measure} {d : Duration} {strict since : Bool}

structure Loop where
  modes : List Mode
  expected : List Literal
  deriving Repr, Lean.ToExpr

structure Trial where
  unit : Measure
  q : Nat
  ref : Reference
  since : Bool
  first : Loop
  second : Loop
  deriving Repr, Lean.ToExpr

def value (m : Mode) : V := .primitive (.text (ascii m.name))

def Loop.matches (line : Loop) (since : Bool) (u : Measure) (a b : Point) :=
  decide (line.modes.length ≤ Arrays.maxLength) &&
  line.modes.all (fun m => TemporalDelta.test since false m a b (plural u) line.expected)

def body (strict since : Bool) (u : Measure) (r : Realm) (a b : Point) (i j : ObjectId)
    (line : Loop) : TemporalInfinity.Step S Mode :=
  fun m => TemporalDelta.Call strict since false m r a b i j (plural u) line.expected

def Loop.Runs (line : Loop) (strict since : Bool) (u : Measure) (r : Realm) (a b : Point)
    (i j : ObjectId) (w z : World S) :=
  TemporalInfinity.ForEach r value (body strict since u r a b i j line) line.modes w z

theorem iterate {line : Loop} (strict : Bool) (live : Live r (TemporalDelta.site a since) w)
    (clean : TemporalOptions.Clean r w) (pair : TemporalDelta.Pair r w a b i j)
    (ok : line.matches since u a b = true) :
    ∃ z, line.Runs strict since u r a b i j w z ∧ w.extendsHeap z := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ok
  have each : TemporalInfinity.Along (body strict since u r a b i j line) line.modes w := by
    intro m mem t wt
    exact TemporalDelta.call strict (live.preserved wt) (clean.preserved wt) (pair.more wt)
      ((Values.checked_all _ _).mp all m mem)
  exact TemporalInfinity.loop r true value each (of_decide_eq_true size)

def Trial.modes (x : Trial) := x.first.modes ++ x.second.modes

def Trial.complete (x : Trial) :=
  decide (x.modes.length = 9) && Rounding.modes.all (fun m => decide (m ∈ x.modes))

theorem covered {x : Trial} (h : x.complete = true) :
    x.modes.length = 9 ∧ ∀ m : Mode, m ∈ x.modes := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true len,fun m => of_decide_eq_true
    ((Values.checked_all _ _).mp all m ?_)⟩
  cases m <;> decide

def Trial.check (x : Trial) (a b : Point) :=
  x.complete && testTotal x.unit x.q a b x.ref &&
  x.first.matches x.since x.unit a b && x.second.matches x.since x.unit a b

end JsProof.Test262.TemporalHalfPoint
