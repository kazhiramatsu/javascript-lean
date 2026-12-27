import Test262PromiseStaticAbort

/-!
A constructor receives one executor and creates a fresh native capability. The forwarding subclass uses the default constructor. The counted subclass saves the exact executor after super. Aggregate methods reserve one payload identifier even for race, where it remains unobservable. Empty group completion and direct scalar settlement agree with the existing asynchronous evaluators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open PromiseMethod (Pair World)
open PromiseTry (State)
open AsyncPromiseTry (Family)
open Values (Datum Text)
open Async (Outcome)

def Method.before (op : Method) (s : State) : State :=
  match op with
  | .group _ => s.reserve
  | _ => s

def Owner.allocate (k : Owner) (s : State) : State :=
  match k with
  | .ordinary => PromiseTry.allocated s .base
  | .forwarding => PromiseTry.allocated s .sub
  | .counted => PromiseTry.prepare s .sub

theorem Owner.native (k : Owner) (s : State) : (k.allocate s).world = s.world.allocate := by
  cases k <;> rfl

def Owner.events (k : Owner) (s : State) : List PromiseTry.Event :=
  let id := s.world.tasks.fresh
  match k with
  | .ordinary => [.allocated .base id]
  | .forwarding => [.allocated .sub id]
  | .counted => [.allocated .sub id,.saved ⟨s.world.fresh⟩,.increment (s.count+1)]

theorem Owner.trace (k : Owner) (s : State) :
    (k.allocate s).trace = s.trace ++ k.events s := by
  cases k with
  | ordinary | forwarding => rfl
  | counted =>
    change ((s.trace ++ [_]) ++ [_]) ++ [_] = _
    rw [List.append_assoc,List.append_assoc]
    rfl

structure Resolver where
  pair : Pair
  reject : Bool
  deriving Repr

def Resolver.call (r : Resolver) (w : World) (x : Async.Value) :=
  w.attempt r.pair (Async.outcome r.reject x)

def Resolver.metadata (_r : Resolver) : Signature := ⟨functionTag,[],1⟩

structure Record where
  object : Nat
  promise : Nat
  resolve : Resolver
  reject : Resolver
  deriving Repr

def fields (id : Nat) (cap : Pair) : Record :=
  ⟨id,cap.dest,⟨cap,false⟩,⟨cap,true⟩⟩

theorem distinct (id : Nat) (cap : Pair) :
    (fields id cap).resolve ≠ (fields id cap).reject := by
  intro eq
  cases congrArg Resolver.reject eq

theorem exclusive (cap : Pair) {w t : World} (first second : Bool) (x y : Async.Value)
    (claimed : (Resolver.mk cap first).call w x = some t) :
    (Resolver.mk cap second).call t y = some t :=
  PromiseMethod.resolve_once claimed (Async.outcome second y)

structure Reply where
  state : State
  family : Family
  promise : Nat
  members : Option Record
  deriving Repr

def reserve (w : World) := {w with nextObject := w.nextObject+1}

def Method.execute (op : Method) (cap : Pair) (w : World) (v : Datum) : Option World :=
  match op with
  | .group which =>
    let g : AsyncPromiseOrder.Group := ⟨cap,w.nextObject,which,0⟩
    AsyncPromiseOrder.complete g (reserve w) (AsyncPromiseOrder.empty g)
  | .resolve => w.attempt cap (.fulfilled (.scalar v))
  | .reject => w.attempt cap (.rejected (.scalar v))
  | .withResolvers => some (reserve w)

def Method.record (op : Method) (id : Nat) (cap : Pair) : Option Record :=
  match op with
  | .withResolvers => some (fields id cap)
  | _ => none

def Request.reply (q : Request) (s : State) (w : World) : Reply :=
  let cap := s.world.fresh
  let ready := q.owner.allocate s
  let t := ready.log (.returned cap.dest)
  ⟨{t with world := w},q.owner.family,cap.dest,q.method.record s.world.nextObject cap⟩

def invoke (s : State) (q : Request) : Option Reply := do
  let t := q.method.before s
  let ready := q.owner.allocate t
  let w ← q.method.execute t.world.fresh ready.world q.input
  return q.reply t w

def Invoked (s : State) (q : Request) (b : Reply) : Prop :=
  ∃ (t : State) (w : World), t = q.method.before s ∧
    q.method.execute t.world.fresh t.world.allocate q.input = some w ∧ b = q.reply t w

theorem invoke_iff (s : State) (q : Request) (b : Reply) :
    invoke s q = some b ↔ Invoked s q b := by
  unfold invoke
  dsimp only
  rw [Owner.native]
  constructor
  · intro h
    obtain ⟨w,run,e⟩ := Async.bind_some h
    exact ⟨_,w,rfl,run,(Option.some.inj e).symm⟩
  · rintro ⟨t,w,rfl,run,rfl⟩
    rw [run]
    rfl

theorem collect (s : AsyncPromiseOrder.State) (op : AsyncPromiseIter.Op) (v : Datum) :
    AsyncPromiseOrder.collect s op [] =
      (do let w ← (Method.group op).execute s.world.fresh s.world.allocate v
          return (.promise s.world.fresh.dest,(s.reserve (s.makeGroup op 0)).replace w)) := rfl

theorem direct (s : World) (v : Datum) (reject : Bool) :
    PromiseMethod.immediate s reject (.scalar v) =
      (do let w ← (if reject then Method.reject else Method.resolve).execute s.fresh s.allocate v
          return (s.fresh.dest,w)) := by cases reject <;> rfl

theorem reusable (w : World) (id : Nat) :
    PromiseMethod.immediate w false (.promise id) = some (id,w) :=
  PromiseMethod.reused w id

end JsProof.Test262.PromiseStatic
