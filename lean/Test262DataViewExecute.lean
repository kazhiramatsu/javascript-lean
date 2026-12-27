import Test262DataViewObserve

/-! Execution over fresh zero-filled buffers. A script can create
aliases, convert a value, catch an error, rebind a local and try again.
A successful store is outside this profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.DataViewRange
open Objects DataViews

def step (h : State) : Statement → Option (Option Event × State)
  | .bind name init => do return (none,← h.bind name init true)
  | .assign name init => do return (none,← h.bind name init false)
  | .detach buffer => do return (none,← h.detach (← h.buffer buffer))
  | .observe p expected => do
    let (reply,t) ← observe h p
    guard (expected.accepts t reply)
    return (some reply,t)

def record : Option Event → List Event → List Event
  | none,trace => trace
  | some value,trace => value :: trace

def run (h : State) : Program → Option (List Event × State)
  | [] => some ([],h)
  | s :: rest => do
    let (out,t) ← step h s
    let (trace,u) ← run t rest
    return (record out trace,u)

def checked (host : Bool) (p : Program) : Bool :=
  decide (requiresHost p = host) && p.any observation && (run {} p).isSome

def check := checked false

end JsProof.Test262.DataViewRange
