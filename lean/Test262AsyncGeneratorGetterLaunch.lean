import Test262AsyncGeneratorGetterAssert

/-!
The program allocates the native promise and fulfills it before defining its own constructor property. Promise ids and heap ids are separate domains. For completed and unopened generators the abrupt constructor lookup rejects the fresh request in the same synchronous segment. At suspended yield it transfers control into catch. The scalar catch return schedules its own await. The caller returns the new request promise and initiates native adoption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values

def Position.broken : Position → Nat
  | .completed _ => 1
  | _ => 0

def Program.prepare (p : Program) : Ops :=
  let pre := match p.position with
    | .completed _ => [Op.alloc]
    | _ => []
  pre ++ [.alloc,fulfil p.position.broken (.scalar p.source.original)]

def close (c : Client) (message : Text) (id : Nat) : Option Plan := do
  let (e,h) ← abrupt message c.heap
  return ({c with heap := h,result := none},
    [.alloc,rejectWith id (.object e),.alloc,on id (id+1),.alloc,deliver (id+1) (id+2)])

def Program.begin (p : Program) (c : Client) : Option Plan :=
  match p.position with
  | .unopened => close c p.source.message 1
  | .completed _ => some (c,[.alloc,on 0 2,.alloc,on 2 3,fulfil 0 Async.undef])
  | .yielding .. => some (c,[.alloc,.alloc,fulfil 2 Async.undef,on 2 1,
      .alloc,on 1 3,.alloc,on 3 4,.alloc,deliver 4 5])

def enact (w : PromiseMethod.World) (plan : Plan) : Option State := do
  return ⟨← execute w plan.2,plan.1⟩

def Program.launch (p : Program) : Option State := do
  let w ← execute {} p.prepare
  let h ← configure p.source.message
  enact w (← p.begin {heap := h})

def barrier (c : Client) (first : Expected) (message : Text)
    (r : Async.Outcome) : Option Plan := do
  let out ← c.answer r
  let ts := out.tests first
  if !passes ts then return c.failure 3 ts
  let (next,ops) ← close (c.record ts) message 4
  return (next,assertions ts ++ ops ++ [fulfil 3 Async.undef])

def recover (c : Client) (message : Text) (replacement : Datum)
    (r : Async.Outcome) : Option Plan := do
  let _ ← c.answer r
  let (e,h) ← abrupt message c.heap
  return ({c with heap := h,caught := some e,result := none},
    [.alloc,.alloc,fulfil 7 (.scalar replacement),on 7 6,fulfil 3 (.promise 6)])

end JsProof.Test262.AsyncGeneratorGetter
