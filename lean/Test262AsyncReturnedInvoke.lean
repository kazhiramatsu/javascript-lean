import Test262AsyncReturnedFactory
import Test262PromiseMethodPost

/-!
Object zero identifies the stored async function or the brand error in disjoint paths. Every native promise comes from World.allocate and every returned value goes through its actual resolving functions. The count update precedes the inner call. Forwarding a native promise queues assimilation and cannot settle the destination inline.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open PromiseMethod (World Link Job Pair)
open Async (Outcome)

def functionValue : Async.Value := .object 0
def functionResult := Outcome.fulfilled functionValue
def brandFailure := Outcome.rejected (.object 0)

def Seed.initial (seed : Seed) : World :=
  match seed with
  | .denied => {nextObject := 1, typeErrors := [0]}
  | .selected .. => {nextObject := 1}

def Seed.begin (seed : Seed) : Option World := do
  let s := seed.initial
  let outer := s.allocate
  match seed with
  | .denied => outer.attempt s.fresh brandFailure
  | .selected false _ => outer.attempt s.fresh functionResult
  | .selected true _ =>
    let t ← outer.allocate.attempt outer.fresh functionResult
    t.attempt s.fresh (.fulfilled (.promise outer.fresh.dest))

def continuation : Link := .thenPair (.callback []) .absent
def notify : Link := .thenPair .done .done
def links := [continuation,continuation,notify]

structure State where
  world : World
  count : Nat := 0
  result : Option Async.Value := none
  deriving Repr

def Seed.launch (seed : Seed) : Option State := do
  let (_,w) ← PromiseMethod.chain (← seed.begin) 0 links
  return {world := w}

def State.withWorld (s : State) (w : World) := {s with world := w}

def State.apply (s : State) (j : Job) : Option State := do
  return s.withWorld (← PromiseMethod.handle s.world j)

def State.enter (s : State) (cap : Pair) : State :=
  let w := (s.world.log (.handler cap.dest functionResult)).log (.argumentCount 1)
  {s with world := w,count := s.count + 1}

def State.returnPromise (s : State) (cap : Pair) (value : Async.Value) : Option State := do
  let inner := s.world.fresh
  let w ← s.world.allocate.attempt inner (.fulfilled value)
  return s.withWorld (← w.attempt cap (.fulfilled (.promise inner.dest)))

def State.call (s : State) (cap : Pair) (fn : Closure) :=
  (s.enter cap).returnPromise cap fn.invoke

theorem incremented {s t : State} {cap : Pair} {fn : Closure}
    (h : s.call cap fn = some t) :
    t.count = s.count + 1 ∧ t.result = s.result := by
  unfold State.call State.returnPromise at h
  obtain ⟨_,_,h⟩ := Async.bind_some h
  obtain ⟨_,_,h⟩ := Async.bind_some h
  cases h
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncReturned
