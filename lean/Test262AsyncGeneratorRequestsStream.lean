import Test262AsyncGeneratorRequestsEvents

/-!
Enqueue always precedes evaluation. A next during execution only appends its request. On each generator await, the generator resolves the current head and continues directly into the next pending request if there is one. The admitted yields await scalar values or a native promise whose only possible settlement is scalar fulfillment. No rejection is coerced to a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
open Values

inductive YieldExpr where
  | literal (v : Datum)
  | later
  | increment
  deriving Repr

def Producer.body : Producer → List (Nat × YieldExpr)
  | .literal xs => [(0,.literal xs.first),(1,.literal xs.second)]
  | .deferred => [(0,.later),(1,.increment)]

structure Stream where
  buffer : Buffer := {}
  code : List (Nat × YieldExpr)
  executing : Bool := false
  counter : Nat := 0
  resolver : Option Nat := none
  marked : Bool := false
  deriving Repr

def initial (producer : Producer) : Stream := {code := producer.body}

def Stream.enqueue (s : Stream) (id : Nat) := {s with buffer := s.buffer.push id}

def scalar (n : Nat) := Async.Value.scalar (.number (Number.ofNat n))

def settle (id : Nat) (r : Response) : AsyncEdge.Op Tag := .settle id (r.result id)

def pauseScalar (fresh id slot : Nat) (x : Async.Value) : Ops :=
  [.alloc,.settle fresh (.fulfilled x),.on fresh (.resume slot id)]

def Stream.suspend (s : Stream) (fresh id slot : Nat) : YieldExpr → Stream × Ops
  | .later => ({s with resolver := some fresh},[.alloc,.on fresh (.resume slot id)])
  | .literal v => (s,pauseScalar fresh id slot (.scalar v))
  | .increment =>
      ({s with counter := s.counter+1},pauseScalar fresh id slot (scalar (s.counter+1)))

def Stream.pump (s : Stream) (fresh : Nat) : Stream × Ops :=
  match s.buffer.pending,s.code with
  | [],_ => ({s with executing := false},[])
  | _ :: _,[] => ({s with executing := false,buffer := s.buffer.close},
      s.buffer.pending.map (fun id => settle id ended))
  | id :: _,(slot,e) :: more =>
    Stream.suspend {s with executing := true,code := more} fresh id slot e

def Stream.submit (s : Stream) (fresh : Nat) : Stream × Ops :=
  let waiting := s.enqueue fresh
  let next := if s.executing then (waiting,[]) else waiting.pump (fresh+1)
  (next.1,.alloc :: next.2)

def Stream.complete (s : Stream) (fresh request : Nat) (tail : List Nat) (v : Datum) :
    Stream × Ops :=
  let response := AsyncGeneratorQueue.Response.item (.scalar v) false
  let advanced := {s with buffer := s.buffer.reply request response tail}
  let next := advanced.pump fresh
  (next.1,settle request response :: next.2)

def Stream.resume (s : Stream) (fresh request : Nat) (r : Async.Outcome) :
    Option (Stream × Ops) := do
  guard s.executing
  let id :: tail := s.buffer.pending | none
  guard (id = request)
  let .fulfilled (.scalar v) := r | none
  return s.complete fresh request tail v

def Stream.release (s : Stream) : Stream × Ops :=
  match s.resolver with
  | none => (s,[])
  | some p => ({s with counter := s.counter+1},
      [.settle p (.fulfilled (scalar (s.counter+1)))])

end JsProof.Test262.AsyncGeneratorRequests
