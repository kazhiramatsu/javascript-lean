import Test262AsyncPromiseOrderSyntax

/-!
All input expressions, including their own nested registrations,
finish before a group is created. Native PromiseResolve reuses a same
constructor promise. Other values get a fresh capability. A fresh
object identifier is reserved for a possible array or AggregateError.
This reservation does not read an input or allocate a promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open Async (Outcome bind_some)
open AsyncPromiseIter (guardSome)

def leaf : Eval Leaf
  | s,.literal v => some (.scalar v,s)
  | s,.head h => do
    let (id,w) ← PromiseMethod.start s.world h
    return (.promise id,s.replace w)

def State.listen (s : State) (source : Nat) (route : Route) : Option State := do
  let l := Listener.mk s.listeners.length source s.world.fresh route
  let w ← s.world.allocate.listen source l.cap.dest l.tag
  return {s with world := w,listeners := l::s.listeners}

def chain (s : State) (v : Async.Value) : List Link → Option (Async.Value × State)
  | [] => some (v,s)
  | link::rest => do
    let .promise id := v | none
    let t ← s.listen id (.client link)
    chain t (.promise s.world.fresh.dest) rest

def arguments (eval : Eval α) (s : State) : List α → Option (List Async.Value × State)
  | [] => some ([],s)
  | x::xs => do
    let (v,t) ← eval s x
    let (vs,u) ← arguments eval t xs
    return (v::vs,u)

def State.makeGroup (s : State) (op : AsyncPromiseIter.Op) (count : Nat) :=
  Group.mk s.world.fresh s.world.nextObject op count

def State.reserve (s : State) (g : Group) : State :=
  {s with world := {s.world.allocate with nextObject := s.world.nextObject+1},
          groups := g::s.groups}

def State.enroll (s : State) (g : Group) (i : Nat) (v : Async.Value) : Option State := do
  let (source,w) ← PromiseMethod.immediate s.world false v
  (s.replace w).listen source (.element g i)

def register (s : State) (g : Group) (i : Nat) : List Async.Value → Option State
  | [] => some s
  | v::vs => do register (← s.enroll g i v) g (i+1) vs

def empty (g : Group) : Option Outcome :=
  match g.op with
  | .race => none
  | .any => some (.rejected g.value)
  | .all | .allSettled => some (.fulfilled g.value)

def complete (g : Group) (w : PromiseMethod.World) : Option Outcome → Option PromiseMethod.World
  | none => some w
  | some r => w.attempt g.cap r

def collect (s : State) (op : AsyncPromiseIter.Op) (values : List Async.Value) :
    Option (Async.Value × State) := do
  let g := s.makeGroup op values.length
  let t ← register (s.reserve g) g 0 values
  let w ← complete g t.world (if values.isEmpty then empty g else none)
  return (.promise g.cap.dest,t.replace w)

theorem reuse (s : State) (g : Group) (i id : Nat) :
    s.enroll g i (.promise id) = s.listen id (.element g i) := rfl

theorem fresh (s : State) (g : Group) (i : Nat) (v : Values.Datum) :
    s.enroll g i (.scalar v) =
      (do let w ← s.world.allocate.attempt s.world.fresh (.fulfilled (.scalar v))
          (s.replace w).listen s.world.fresh.dest (.element g i)) := by
  change ((s.world.allocate.attempt s.world.fresh (.fulfilled (.scalar v)) >>= fun w =>
      some (s.world.fresh.dest,w)) >>= fun p =>
        (s.replace p.2).listen p.1 (.element g i)) = _
  cases s.world.allocate.attempt s.world.fresh (.fulfilled (.scalar v)) <;> rfl

theorem empty_race (s : State) :
    collect s .race [] = some (.promise s.world.fresh.dest,s.reserve (s.makeGroup .race 0)) := rfl

theorem installed {s t : State} {source : Nat} {route : Route}
    (ok : s.listen source route = some t) :
    t.listeners = ⟨s.listeners.length,source,s.world.fresh,route⟩::s.listeners ∧
    t.groups = s.groups ∧ t.entries = s.entries := by
  unfold State.listen at ok
  obtain ⟨_,_,ok⟩ := bind_some ok
  cases ok
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseOrder
