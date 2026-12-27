import Test262AsyncPromiseFinallyAllocate

/-!
The synchronous script prepares its promises and registers its callbacks. For the helper scripts, the override becomes observable only after registration and before the first job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome bind_some)
open PromiseMethod (Pair World Segment)

def initialWorld (f : File) : World :=
  { nextObject := 1, helpers := f.helper }

def File.origin : File → Cause
  | .count .create .. => .explicit
  | .count .reject .. | .reuse true .. | .thunk true .. => .reject
  | _ => .resolve

def File.prepare (f : File) (s : State) : Option State :=
  match f with
  | .reuse reject n .. => do
    let (_,t) ← immediate s f.family f.origin (Async.outcome reject (PromiseMethod.number n))
    return t
  | _ => some s

def File.routes (f : File) : List Route :=
  if f.isResolving then [.returned,.host] else
    [.cleanup,.observer f.hasBoth] ++ (if f.hasHost then [.host] else [])

def registerAll (f : File) (s : State) (id : Nat) : List Route → Option State
  | [] => some s
  | head :: rest => do
    let (application,t) ← register f s id head
    let .entered child := application | none
    registerAll f t child.dest rest

def File.launch (f : File) : Option State := do
  let (id,s) ← immediate {world := initialWorld f} f.family f.origin f.initial
  let ready ← f.prepare s
  registerAll f ready id f.routes

variable {f : File} {s t : State} {id : Nat} {routes : List Route}

theorem prepare_segment (h : f.prepare s = some t) : Segment s.world t.world := by
  cases f with
  | reuse =>
    rw [File.prepare] at h
    obtain ⟨⟨_,_⟩,done,h⟩ := bind_some h
    cases h
    exact immediate_segment done
  | _ => cases h; exact .refl _

theorem registerAll_segment (h : registerAll f s id routes = some t) :
    Segment s.world t.world := by
  induction routes generalizing s id with
  | nil => cases h; exact .refl _
  | cons head rest ih =>
    rw [registerAll] at h
    obtain ⟨⟨a,u⟩,done,h⟩ := bind_some h
    cases a with
    | denied => cases h
    | entered => exact (register_segment done).trans (ih h)

theorem launch_segment (h : f.launch = some t) : Segment (initialWorld f) t.world := by
  unfold File.launch at h
  obtain ⟨⟨_,_⟩,start,h⟩ := bind_some h
  obtain ⟨_,ready,h⟩ := bind_some h
  exact ((immediate_segment start).trans (prepare_segment ready)).trans (registerAll_segment h)

end JsProof.Test262.AsyncPromiseFinally
