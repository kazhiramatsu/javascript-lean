import Test262DataViewByteArguments

/-! Stateful script execution. Writes apply only to prepared
in-bounds accesses. A caught exception changes no bytes. A subsequent
call always sees the previous writes even through a different view. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000

namespace JsProof.Test262.DataViewBytes
open Objects DataViews
open DataViewRange (State Expect)

inductive Event where
  | read (access : Access) (result : V)
  | wrote (access : Access) (change : Update)
  | failed (reason : Failure)
  | value (result : V)
  deriving Repr, Lean.ToExpr

def Event.reply : Event → Except DataViews.Error V
  | .read _ x | .value x => .ok x
  | .wrote .. => .ok .undef
  | .failed f => .error f.error

def Event.accepts (h : State) (event : Event) (expected : Expect) : Bool :=
  match event.reply,expected with
  | .ok actual,.same rhs =>
    match rhs.eval h with
    | none => false
    | some x => Properties.same actual x
  | .error .typeError,.typeError | .error .rangeError,.rangeError => true
  | .error (.thrown (.object id)),.test262Error =>
    h.exceptions.any fun item => decide (item = id)
  | _,_ => false

def finish (h : World) (s : State) : Except Failure Access → Option (Event × World)
  | .error why => some (.failed why,{h with scope := s})
  | .ok a => do
    if a.op.write then
      let w ← a.update
      return (.wrote a w,{h with scope := s, writes := w::h.writes})
    let v ← inspect a.span a.op.format h.writes
    return (.read a v,{h with scope := s})

def access (h : World) : Source → Option (Event × World)
  | .apply c => do
    let args ← c.plan h
    let (result,s) :=
      prepare (DataViewTable.slots h.scope.heap) args.receiver c.op args.conversions h.scope
    finish h s result
  | .byte id i => do
    let a ← h.scope.byte id i
    let v ← inspect a.span a.op.format h.writes
    return (.read a v,h)
  | .metadata id key => do
    match ← h.scope.metadata id key with
    | .error why => return (.failed why,h)
    | .ok x => return (.value x,h)
  | .name id => do return (.value (← h.scope.heap.lookup id),h)

def capture (s : State) (sink : Option (String × Bool)) (event : Event) : Option State := do
  let .ok v := event.reply | none
  let some (name,fresh) := sink | return s
  guard ((s.heap.lookup name).isNone = fresh)
  return {s with heap := s.heap.declare name v}

def step (h : World) : Action → Option (Option Event × World)
  | .bind nm init fresh => do return (none,{h with scope := ← h.scope.bind nm init fresh})
  | .factory nm key ret => do
    let (entry,s) ← factory h.scope nm key ret
    return (none,{h with scope := s, methods := entry::h.methods})
  | .invoke c sink => do
    let (event,t) ← access h (.apply c)
    let next ← capture t.scope sink event
    return (some event,{t with scope := next})
  | .test source expected => do
    let (event,t) ← access h source
    guard (event.accepts t.scope expected)
    return (some event,t)

def record : Option Event → List Event → List Event
  | none,rest => rest
  | some e,rest => e::rest

def run (h : World) : Program → Option (List Event × World)
  | [] => some ([],h)
  | act :: tail => do
    let (event,t) ← step h act
    let (trace,u) ← run t tail
    return (record event trace,u)

def check (p : Program) : Bool :=
  p.any assertion && match run {} p with
    | none => false
    | some (_,s) => !s.writes.isEmpty

end JsProof.Test262.DataViewBytes
