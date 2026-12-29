import Test262CallMemberRealm
import Test262CallMemberRead

/-!
Expression evaluation distinguishes GetValue from callability. The nested reference rejects undefined before the argument starts. Calling a primitive reads the argument first. A direct eval of one expression uses the caller's bindings, this value and strictness. Its source is rechecked before entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallMember
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object Outcome)
open Objects.CallSequence (Argument Action Target dispatch reference member single)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Probe fresh globalId)

open Objects.Compound (chain)
open Objects.Invocation (getV)
open Objects.CallSequence (Dispatched dispatch_iff)

def objectAddress (h : Store) : Option V := do
  pure (.object (← h.extra.obj))

def target (strict : Bool) (x : Site) : Action Memory Target := fun h => do
  match x with
  | .outer =>
    let receiver := AsyncActivation.bindThis globalId strict .absent
    member ops receiver (key "bar") h
  | .base => member ops (← objectAddress h) (key "bar") h
  | .missing => member ops (← objectAddress h) (key "foo") h
  | .nested =>
    let base ← objectAddress h
    chain (getV ops h base (key "bar")) fun v t => member ops v (key "gar") t

def foo : Action Memory V := fun h =>
  dispatch ops h (reference (fun t => getV ops t (.object globalId) (key "foo")) .undef) []

def evaluate (arg : Input) : Action Memory V := fun h => do
  let t := log h .argument
  match arg with
  | .foo => foo t
  | .getter _ => getV ops t (← objectAddress t) (key "bar")

def evaluateCall (strict : Bool) (q : Request) (h : Store) :=
  dispatch ops h (target strict q.site) [single (evaluate q.arg)]

theorem selected {strict q h out} (ok : evaluateCall strict q h = some out) :
    Dispatched ops h (target strict q.site) [single (evaluate q.arg)] out :=
  dispatch_iff.mp ok

theorem sameOperand (h : Store) (strict : Bool) (site : Site) :
    evaluateCall strict ⟨site,.getter false⟩ h = evaluateCall strict ⟨site,.getter true⟩ h := rfl

-- Failing to read the second callee reference skips even a throwing argument.
theorem missingBase {h i t} (address : objectAddress h = some (.object i))
    (undefinedBar : getV ops h (.object i) (key "bar") = some (.normal .undef,t))
    (strict : Bool) (args : List (Argument Memory)) :
    dispatch ops h (target strict .nested) args = some (.typeError,t) := by
  apply Objects.CallSequence.evaluationStops
  change (objectAddress h).bind (fun base => chain (getV ops h base (key "bar"))
    fun v u => member ops v (key "gar") u) = _
  rw [address]
  change chain (getV ops h (.object i) (key "bar")) _ = _
  rw [undefinedBar]
  rfl

-- A successfully read primitive still requires all argument effects.
theorem afterArgument {strict q h prim receiver t x u}
    (resolved : target strict q.site h = some (.normal ⟨.primitive prim,receiver⟩,t))
    (done : evaluate q.arg t = some (.normal x,u)) :
    evaluateCall strict q h = some (.typeError,u) := by
  have one : single (evaluate q.arg) t = some (.normal [x],u) := by
    rw [single,done]; rfl
  exact Objects.CallSequence.invalid (vs:=[x]) resolved (.next one .done)
    (fun _ bad => by cases bad)

def start (strict : Bool) (p : Program) : Option Store := do
  guard (!(strict && p.request.site == .outer))
  let h ← prepare p
  match p.direct with
  | none => pure h
  | some s =>
    if Read.compiled s = some p.request then some (log h .direct) else none

theorem directSource {strict p h s} (yes : p.direct = some s) (ok : start strict p = some h) :
    Read.compiled s = some p.request ∧ ∃ t, prepare p = some t ∧ h = log t .direct := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨t,made,ok⟩ := unpack ok
  rw [yes] at ok
  change (if Read.compiled s = some p.request then some (log t .direct) else none) = _ at ok
  split at ok
  next good => cases ok; exact ⟨good,t,made,rfl⟩
  next => cases ok

end JsProof.Test262.CallMember
