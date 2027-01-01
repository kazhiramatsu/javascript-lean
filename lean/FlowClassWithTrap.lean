import FlowClassWithGetter

/-! Resolve a revocable wrapper before dispatch. Captured arguments and
    reflected method logs are written in their source order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def target (i : ObjectId) : Built (actual i) := by
  apply read.follow
  intro s
  cases find i s.wrappers with
  | none => exact result i
  | some link =>
    dsimp only
    cases link.off with
    | true => exact fault .revoked
    | false => exact result link.target

def captureArg (link : Wrapper) (k : Key) (x : String) (v : Capture) :
    Built (alter fun s => s.capture link k x v) := by
  cases v with
  | handler => exact assignment x (.object link.handler)
  | target => exact assignment x (.object link.target)
  | prop =>
    cases k with
    | string t => exact assignment x (.primitive (.text t))
    | symbol => exact assignment x (.symbol 0)

def capture (link : Wrapper) (k : Key) :
    (xs : List (String × Capture)) → Built (saveAll link k xs)
  | [] => result ()
  | (x,v)::rest => (captureArg link k x v).follow fun _ => capture link k rest

def customHas (h : Has) (link : Wrapper) (k : Key) : Built (custom h link k) := by
  apply (capture link k h.captures).follow
  intro _
  cases h.active k with
  | false => exact result (some Objects.Value.undef)
  | true =>
    cases h.outcome with
    | raises => exact fault .callback
    | returns v => exact result (some v)

def push (x : String) (text : Values.Text) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun id => fetch (find id s.logs) fun prev =>
  .write {s with logs := (id,prev ++ [text]) :: s.logs} (.done ())

theorem push_effect (x text s) : effect (push x text) s = (s.push x text).map receipt := by
  rw [push,effect,World.push]
  apply Flow.Linear.Gate.found
  intro id
  apply Flow.Linear.Gate.found
  intro prev
  rfl

def logText (x : String) (text : Values.Text) : Built (alter fun s => s.push x text) :=
  changed (push x text) (push_effect x text)

end JsProof.Test262.ProxyWith.ScopeFlow
