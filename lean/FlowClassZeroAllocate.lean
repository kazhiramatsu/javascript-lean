import FlowClassRegExpCursorSetup
import FlowClassRegExpSharedObserve
import FlowClassRegExpMatchInvoke
import Test262RegExpZero

/-! A conversion hook has its own identity. The alternative callback captures a value, clears the supply and installs an accessor on a fresh result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

def save (k : String) (v : V) : Code Unit :=
  .read fun h => .write (write h k v) (.done ())

def attachPlan (k : Key) : Code ObjectId :=
  (allocate (proto 0)).bind fun target =>
  (allocate (proto functionPrototype)).bind fun fn =>
    .read fun h =>
      .write (h.setNode target (proto 0 [(k,.fresh (.object fn))])) <|
        (save poison (.object fn)).bind fun _ => .done target

theorem attach_effect (k h) : effect (attachPlan k) h = some (attach h k) := rfl

def directPlan : OutcomeCode V :=
  (allocate (proto 0)).bind fun i =>
  (attachPlan Conversion.toStringKey).bind fun obj =>
    .read fun h =>
      .write (h.setNode i (proto 0 [(zeroKey,.fresh (.object obj))])) (.done (.normal (.object i)))

theorem direct_effect (h) : effect directPlan h = some (direct h) := rfl

def issuePlan (v : V) : OutcomeCode V :=
  (save captured v).bind fun _ =>
  (save pending exhausted).bind fun _ =>
  (allocate (proto 0)).bind fun i =>
  (allocate (proto functionPrototype)).bind fun fn => .read fun h =>
    .write (h.setNode i (proto 0 [(zeroKey,.accessor (some fn) none true true)])) <|
      (save reader (.object fn)).bind fun _ => .done (.normal (.object i))

theorem issue_effect (h v) : effect (issuePlan v) h = some (issue h v) := rfl

end JsProof.Test262.RegExpZero.ZeroFlow
