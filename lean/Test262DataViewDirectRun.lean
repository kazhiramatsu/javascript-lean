import Test262DataViewDirectOps

/-! Deterministic execution of complete direct construction scripts.
Abrupt assertions continue from the state after the throwing operation,
including any conversion calls and thrown object allocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews Construction
open DataViewRange (State)
open DataViewBytes (World)

inductive Event where
  | bound (name : String)
  | created (name : String) (v : Construction.View)
  | caught (e : Fault)
  | same (v : Objects.Value)
  deriving Repr, Lean.ToExpr

def step (h : World) : Statement → Option (Event × World)
  | .bind name declare init => (bind h name declare init).map (fun t => (.bound name,t))
  | .view name declare r =>
    if (h.scope.heap.lookup name).isNone = declare then do
      let args ← r.resolve h
      let (.ok v,t) := args.execute r.construct | none
      return (.created name v,write h (commit t v) name (.object v.created.object))
    else none
  | .abrupt expected r => do
    let args ← r.resolve h
    let (.error e,t) := args.execute r.construct | none
    guard (expected.accepts t e)
    return (.caught e,{h with scope := t})
  | .check what expected => do
    let x ← what.eval h.scope
    let y ← expected.eval h.scope
    guard (Properties.same x y)
    return (.same x,h)

def run (h : World) : Program → Option (List Event × World)
  | [] => some ([],h)
  | action :: rest => do
    let (e,t) ← step h action
    let (events,u) ← run t rest
    return (e :: events,u)

def check (p : Program) : Bool := p.any observes && (run initial p).isSome

inductive Step (h : World) : Statement → Event → World → Prop where
  | bindValue : bind h name declare init = some t →
      Step h (.bind name declare init) (.bound name) t
  | constructed {r : Request} :
      (h.scope.heap.lookup name).isNone = declare →
      r.resolve h = some args →
      Succeeded args r.construct v t →
      Step h (.view name declare r) (.created name v)
        (write h (commit t v) name (.object v.created.object))
  | caught {r : Request} :
      r.resolve h = some args →
      Constructs (args.input r.construct) fresh args.scope (.error e,t) →
      Thrown.accepts t e expected = true →
      Step h (.abrupt expected r) (.caught e) {h with scope := t}
  | same {what : Check} {expected : Expected} :
      what.eval h.scope = some x → expected.eval h.scope = some x →
      Step h (.check what expected) (.same x) h

inductive Runs : World → Program → List Event → World → Prop where
  | nil : Runs h [] [] h
  | cons : Step h s e t → Runs t rest events u → Runs h (s :: rest) (e :: events) u

end JsProof.Test262.DataViewDirect
