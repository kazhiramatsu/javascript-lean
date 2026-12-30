import Test262RegExpExecOrderObserve

/-! Direct calls support an exact null result, an asserted TypeError,
and try/catch of a specific thrown primitive. Catch compares the
actual completion. The explicit failure after a normal return in the
try body cannot satisfy that comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

inductive Invocation where
  | miss (s : Text)
  | fails (s : Text)
  | catches (before : Option Bool) (signal want : Signed)
  deriving Lean.ToExpr

def Invocation.prepare (s : Frame) : Invocation → Objects.Value × Frame
  | .miss t | .fails t => (.primitive (.text t),s)
  | .catches b n _ =>
    let (i,t) := install s (.signal b n)
    (.object i,t)

def Invocation.expected : Invocation → Objects.Completion Objects.Value
  | .miss _ => .normal (.primitive .null)
  | .fails _ => .typeError
  | .catches _ _ n => .throwValue (numeric n)

def Invocation.paths (a : Active) (cmd : Invocation) :=
  match cmd with
  | .fails _ => [typeError,execAt a.id]
  | _ => [execAt a.id]

def direct (s : Frame) (a : Active) (cmd : Invocation) : Option Frame := do
  if resolve s.heap (cmd.paths a) then
    let input := cmd.prepare s
    let (c,t) ← call input.2.hooks a input.2.heap builtinExec (.object a.id) [input.1]
    if c = cmd.expected then some {input.2 with heap := t} else none
  else none

def Directed (s : Frame) (a : Active) (cmd : Invocation) (t : Frame) :=
  Resolved s.heap (cmd.paths a) ∧ t = {(cmd.prepare s).2 with heap := t.heap} ∧
  Presented (cmd.prepare s).2.hooks a (cmd.prepare s).2.heap (cmd.prepare s).1
    (cmd.expected,t.heap)

theorem directed (ok : direct s a cmd = some t) : Directed s a cmd t := by
  unfold direct at ok
  split at ok
  next path =>
    obtain ⟨⟨c,h⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next eq => subst c;cases rest;exact ⟨resolved path,rfl,presented.mp ran⟩
    next => cases rest
  next => cases ok

end JsProof.Test262.RegExpExecOrder
