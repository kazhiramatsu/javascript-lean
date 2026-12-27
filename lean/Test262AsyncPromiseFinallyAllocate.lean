import Test262AsyncPromiseFinallyCheck

/-!
A derived constructor increments its counter before delegating to super. The constructor of each result capability is the species of the receiver. Only inherited @@species with the standard getter is present. Cross-family resolution of a promise is outside this reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome bind_some)
open PromiseMethod (Pair World Segment)

def constructPromise (s : State) (family : Constructor) (cause : Cause) : State :=
  let count := match family with
    | .counted => s.count + 1
    | _ => s.count
  let called := {s with count}
  { called with
    world := called.world.allocate
    allocations := called.allocations ++ [⟨called.world.fresh.dest,family,cause⟩]}

def immediate (s : State) (family : Constructor) (cause : Cause) (r : Outcome) :
    Option (Nat × State) := do
  let next := constructPromise s family cause
  let w ← next.world.attempt s.world.fresh r
  return (s.world.fresh.dest,next.replace w)

def State.constructorOf (s : State) (id : Nat) : Option Constructor := do
  let b ← select s.allocations id
  guard (b.id == id)
  return b.family

def promiseResolve (s : State) (family : Constructor) (v : Async.Value) :
    Option (Nat × State) :=
  match v with
  | .promise id => if s.constructorOf id == some family then some (id,s) else none
  | _ => immediate s family .cleanup (.fulfilled v)

theorem reuse_same (s : State) (family : Constructor) (id : Nat)
    (eq : s.constructorOf id = some family) :
    promiseResolve s family (.promise id) = some (id,s) := by
  rw [promiseResolve,eq]
  cases family <;> rfl

theorem counted (s : State) (cause : Cause) :
    let t := constructPromise s .counted cause
    t.count = s.count + 1 ∧ t.world.tasks.fresh = s.world.tasks.fresh + 1 ∧
      t.allocations = s.allocations ++ [⟨s.world.tasks.fresh,.counted,cause⟩] :=
  ⟨rfl,rfl,rfl⟩

inductive Application where
  | entered (child : Pair)
  | denied (e : Async.Value)
  deriving Repr

def delegate (s : State) (c : Call) : Option (Application × State) := do
  let family ← s.constructorOf c.source
  let next := constructPromise s family c.route.cause
  let w ← next.world.listen c.source c.child.dest (c.route.target c.child)
  return (.entered c.child, next.replace w)

def afterCheck (s : State) (c : Call) : Outcome → Option (Application × State)
  | .rejected e => some (.denied e,s)
  | .fulfilled _ => delegate s c

def register (f : File) (s : State) (source : Nat) (route : Route) :
    Option (Application × State) := do
  let c := makeCall f s source route
  let xs ← checks f s c
  let (r,w) := verify s.world xs
  afterCheck {s with world := w, calls := s.calls ++ [c]} c r

theorem denied_before_constructor (s : State) (c : Call) (e : Async.Value) :
    afterCheck s c (.rejected e) = some (.denied e,s) := rfl

variable {s t : State} {id : Nat} {r : Outcome} {family : Constructor} {cause : Cause}
  {v : Async.Value} {a : Application} {c : Call} {f : File} {route : Route}

theorem immediate_segment (ok : immediate s family cause r = some (id,t)) :
    Segment s.world t.world := by
  unfold immediate at ok
  obtain ⟨_,done,h⟩ := bind_some ok
  cases h
  exact (Segment.allocate _).trans (Segment.attempt done)

theorem resolve_segment (ok : promiseResolve s family v = some (id,t)) :
    Segment s.world t.world := by
  cases v with
  | promise n =>
    rw [promiseResolve] at ok
    cases flag : (s.constructorOf n == some family) <;> rw [flag] at ok
    · cases ok
    · cases ok; exact .refl _
  | _ => exact immediate_segment ok

theorem delegate_segment (ok : delegate s c = some (a,t)) :
    Segment s.world t.world := by
  unfold delegate at ok
  obtain ⟨_,_,ok⟩ := bind_some ok
  obtain ⟨_,listen,h⟩ := bind_some ok
  cases h
  exact (Segment.allocate _).trans (Segment.listen listen)

theorem afterCheck_segment (ok : afterCheck s c r = some (a,t)) :
    Segment s.world t.world := by
  cases r with
  | rejected => cases ok; exact .refl _
  | fulfilled => exact delegate_segment ok

theorem register_segment (ok : register f s id route = some (a,t)) :
    Segment s.world t.world := by
  unfold register at ok
  obtain ⟨xs,_,ok⟩ := bind_some ok
  exact (verify_segment s.world xs).trans (afterCheck_segment ok)

end JsProof.Test262.AsyncPromiseFinally
