import ObjectDateArgument
import ObjectDateCallNow
import ObjectIntlOptions

/-!
ECMA-402 §§20.4.1–3. Require the Date brand before any argument conversion. An invalid time returns the specified string. Only a finite time reaches CreateDateTimeFormat, with method-specific required and default component sets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateReceiver
open Values (Text)
open Dates (Epoch World)
open Options (ascii)

inductive Method where
  | all | date | time
  deriving Repr, Lean.ToExpr, DecidableEq

def methods : List Method := [.all,.date,.time]
def Method.name : Method → String
  | .all => "toLocaleString"
  | .date => "toLocaleDateString"
  | .time => "toLocaleTimeString"

inductive Need where
  | any | date | time
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.need : Method → Need
  | .all => .any
  | .date => .date
  | .time => .time

def invalid := Value.primitive (.text (ascii "Invalid Date"))
abbrev Next (S : Type) := Need → Method → Int → List Value → World S → Dates.Step S Value

variable {S : Type}

def run (m : Method) (w : World S) (self : Value) (args : List Value) (k : Next S) :=
  Dates.enter w self args fun _ e values h =>
    match e with
    | .invalid => some (.normal invalid,h)
    | .finite n => k m.need m n values h

theorem unbranded {w : World S} {self} (none : w.slot self = Option.none)
    (m args k) : run m w self args k = some (.typeError,w) :=
  (Dates.rejected_iff args).mpr none _

theorem invalidDate {w : World S} {i} (bad : w.internal i = some .invalid)
    (m args k) : run m w (.object i) args k = some (.normal invalid,w) := by
  rw [run,Dates.accepted bad]

theorem live {w : World S} {i n} (valid : w.internal i = some (.finite n))
    (m args k) : run m w (.object i) args k = k m.need m n args w := by
  rw [run,Dates.accepted valid]

def freshDate (proto : ObjectId) : Object := {prototype:=some proto}
def allocated (w : World S) (proto : ObjectId) (e : Epoch) :=
  w.push (freshDate proto) (some e)

theorem stored (w : World S) (proto : ObjectId) (e : Epoch) :
    (allocated w proto e).internal w.heap.nodes.length = some e :=
  (w.pushed (freshDate proto) (some e)).2.2.1

theorem current (w : World S) (proto : ObjectId) (clock : Dates.CallNow.Reading)
    (m args k) :
    let s := allocated w proto (.finite clock.milliseconds)
    run m s (.object w.heap.nodes.length) args k = k m.need m clock.milliseconds args s :=
  live (stored w proto _) _ _ _

theorem afterClip {n : Values.Number} (bad : n.finiteUnits = none)
    (w : World S) (proto sym : Nat) (ops : Conversion.Operations S) :
    Dates.Argument.Steps ops sym w (.primitive (.number n)) (.normal .invalid,w.heap) ∧
    Dates.TimeClip.Clips n .invalid ∧
    let s := allocated w proto .invalid
    w.heap.node w.heap.nodes.length = none ∧ s.heap.node w.heap.nodes.length = some (freshDate proto) ∧
    w.extendsHeap s ∧ ∀ m args k, run m s (.object w.heap.nodes.length) args k =
      some (.normal invalid,s) := by
  have clip : Dates.TimeClip.Clips n .invalid := .nonfinite bad
  have out : Dates.TimeClip.run n = .invalid := Dates.TimeClip.run_iff.mpr clip
  have made := w.pushed (freshDate proto) (some .invalid)
  refine ⟨Dates.Argument.run_iff.mp ?_,clip,made.1,made.2.1,made.2.2.2,
    fun m args k => invalidDate (stored w proto _) m args k⟩
  change some (Completion.normal (Dates.TimeClip.run n),w.heap) = _
  rw [out]

end JsProof.Objects.Intl.DateReceiver
