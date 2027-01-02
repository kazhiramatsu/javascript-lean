import FlowClassStringCallbackObserve

/-! Allocate the returned object, then its conversion method, then install
    the method. A direct throw never reaches the conversion of a return value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open Values (Text)
open Strings.Replacement (Mode)
variable {h t : World}

abbrev Port := List V → OutcomeCode V
def Implements (port : Port) (body : Callback) :=
  ∀ h args, effect (port args) h = body h args

def fresh (failure : Bool) : OutcomeCode V :=
  (allocate (proto 0)).bind fun i => (allocate {}).bind fun j =>
    .read fun u =>
      let obj := proto 0 [(Conversion.toStringKey,.fresh (.object j))]
      .write (u.setNode i obj) <| .read fun w =>
        .write {w with extra.bodies := (j,method failure) :: w.extra.bodies}
          (.done (.normal (.object i)))

theorem fresh_effect (h failure) :
    effect (fresh failure) h = some (.normal (.object h.nodes.length),returned h failure) := rfl

def callback : Behavior → Port
  | .raise,_ => StringScripts.StringFlow.raise
  | .convertError,_ => fresh true
  | .symbol,_ => fresh false
  | .fixed s,_ => .done (.normal (.primitive (.text s)))

theorem implemented (b) : Implements (callback b) b.call := by
  intro h args
  cases b <;> rfl

theorem callback_exit (b : Behavior) (args : List V) {value} :
    Runs machine (callback b args) h value t ↔ b.call h args = some (value,t) := by
  rw [Flow.Linear.runs_iff,implemented b]

end JsProof.Test262.StringCallback.CallFlow
