import Test262GeneratorResourceScope
import Test262AsyncGeneratorRequestsBuffer
import Test262AsyncGeneratorBrandSlots
import Test262AsyncPromise

/-!
Two independent queues. The native method promise identities are
also the request identities. Fulfilment sends an iterator result to
the head only. The client's await job cannot run inline.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)
open AsyncGeneratorRequests (Buffer)
open AsyncGeneratorQueue (Response)
open AsyncGeneratorBrand (Phase)

inductive Event where
  | yielded
  | first (request : Nat)
  | released
  | disposed
  | last (request : Nat)
  | report (unused : Nat)
  deriving DecidableEq, Repr

abbrev Tasks := Async.State Event
abbrev Job := Async.Job Event

structure Actor where
  fr : Frame
  phase : Phase := .start
  requests : Buffer := {}
  tasks : Tasks := {}
  history : List Event := []
  reports : List (List V) := []

def Actor.fresh (s : Actor) := s.tasks.fresh
def Actor.alloc (s : Actor) : Actor := {s with tasks:=s.tasks.alloc}

def Actor.settle (s : Actor) (id : Nat) (out : Async.Outcome) : Option Actor := do
  return {s with tasks:=← s.tasks.settle id out}

def Actor.listen (s : Actor) (id : Nat) (k : Event) : Option Actor := do
  return {s with tasks:=← s.tasks.subscribe id k}

def Actor.mark (s : Actor) : Option Actor := do
  return {s with fr:=← snapshot s.fr}

def valid (phase : Phase) :=
  AsyncGeneratorBrand.validate none (some {context:=true,state:=some phase,queue:=true})

def Actor.submit (s : Actor) : Option Actor := do
  let .normal () := valid s.phase | none
  return {s.alloc with requests:=s.requests.push s.fresh}

def Actor.issue (s : Actor) : Option Actor := do
  let t ← s.submit
  match s.phase with
  | .start | .yielded => return {t with phase:=.executing}
  | _ => none

def answer (done : Bool) : Response := .item Async.undef done
def undefined := Async.Outcome.fulfilled Async.undef

def Actor.send (s : Actor) (done : Bool) : Option Actor := do
  let [id] := s.requests.pending | none
  let r := answer done
  let t ← s.settle id (r.result id)
  return {t with
    requests:=s.requests.reply id r []
    phase:=if done then .completed else .yielded}

theorem submitted (s : Actor) (h : s.requests.Ordered) :
    ∃ t, s.submit = some t ∧ t.requests.Ordered ∧
      t.tasks.lookup s.fresh = some (.pending []) ∧ t.fr = s.fr := by
  unfold Actor.submit valid
  rw [(AsyncGeneratorBrand.empty_brand _).1]
  exact ⟨_,rfl,h.push _,s.tasks.allocated,rfl⟩

theorem sent {s t : Actor} {done : Bool} (h : s.requests.Ordered)
    (ok : s.send done = some t) :
    t.requests.Ordered ∧ t.requests.pending = [] ∧
    t.requests.delivered.map Prod.fst = s.requests.issued := by
  rw [Actor.send] at ok
  cases law : s.requests.pending with
  | nil => rw [law] at ok;cases ok
  | cons i tail =>
    cases tail with
    | cons => rw [law] at ok;cases ok
    | nil =>
      rw [law] at ok
      obtain ⟨_,_,eq⟩ := unpack ok
      cases eq
      have ordered := h.reply law (answer done)
      exact ⟨ordered,rfl,ordered.drained rfl⟩

theorem delayed {s : Actor} {id out}
    (ready : s.tasks.lookup id = some (.settled out)) (k : Event) :
    ∃ t, s.listen id k = some t ∧ t.fr = s.fr ∧
      t.tasks.queue = List.append s.tasks.queue [(k,out)] := by
  rw [Actor.listen,Async.State.subscribe_settled ready]
  exact ⟨_,rfl,rfl,rfl⟩

theorem registered {s : Actor} {id ks}
    (pending : s.tasks.lookup id = some (.pending ks)) (k : Event) :
    ∃ t, s.listen id k = some t ∧ t.fr = s.fr ∧ t.tasks.queue = s.tasks.queue ∧
      t.tasks.lookup id = some (.pending (List.append ks [k])) := by
  rw [Actor.listen,Async.State.subscribe_pending pending]
  exact ⟨_,rfl,rfl,rfl,s.tasks.put_here ..⟩

end JsProof.Test262.GeneratorResource
