import Test262AsyncPromiseOrderClient

/-!
Reaction jobs are routed by the derived promise's fresh capability.
Each job has one record with the native argument and sequence before
and after the callback. Cycles or extra unrecognized jobs are never
silently dropped at the listener bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (Pair Job World)
open Async (Outcome bind_some)

def findListener (cap : Pair) : List Listener → Option Listener
  | [] => none
  | l::rest => if l.cap = cap then some l else findListener cap rest

def decode (s : State) : Job → Option Listener
  | (.reaction cap (.thenPair .absent .absent),_) => findListener cap s.listeners
  | _ => none

def respond (s : State) (l : Listener) (r : Outcome) : Option World :=
  match l.route with
  | .client link => client s l.cap r link
  | .element g i => element s l.cap g i r

def record (s : State) (l : Listener) (r : Outcome) (w : World) : Entry :=
  ⟨l,r,s.world.sequence,w.sequence⟩

def State.advance (s : State) (l : Listener) (r : Outcome) (w : World) :=
  {s with world := w,entries := s.entries ++ [record s l r w]}

def handle (s : State) (j : Job) : Option State := do
  let l ← decode s j
  let w ← respond s l j.2
  return s.advance l j.2 w

def pop (s : State) := s.replace (PromiseMethod.pop s.world)

def engine : Reactions.Engine State Job := ⟨fun s => s.world.tasks.queue,pop,handle⟩

def File.run (f : File) : Option State := do
  let first ← f.start
  engine.run first first.listeners.length

def File.Execution (f : File) (last : State) : Prop :=
  ∃ first history, f.start = some first ∧ Reactions.Runs engine first history last ∧
    history.length ≤ first.listeners.length

theorem File.run_iff (f : File) (last : State) : f.run = some last ↔ f.Execution last := by
  unfold run
  constructor
  · intro ok
    obtain ⟨first,started,ok⟩ := bind_some ok
    obtain ⟨history,steps,len⟩ := Reactions.Engine.sound ok
    exact ⟨first,history,started,steps,len⟩
  · rintro ⟨first,history,started,steps,len⟩
    rw [started]
    change engine.run first first.listeners.length = some last
    obtain ⟨extra,total⟩ := Nat.exists_eq_add_of_le len
    rw [total]
    exact steps.replay extra

theorem File.Execution.unique {f : File} {s t : State} (x : f.Execution s) (y : f.Execution t) :
    s = t := Option.some.inj (((f.run_iff s).mpr x).symm.trans ((f.run_iff t).mpr y))

theorem found {cap : Pair} {ls : List Listener} {l : Listener}
    (ok : findListener cap ls = some l) : l ∈ ls ∧ l.cap = cap := by
  induction ls with
  | nil => cases ok
  | cons a ls ih =>
    rw [findListener] at ok
    by_cases same : a.cap = cap
    · rw [ite_eq_left same] at ok
      cases ok
      exact ⟨.head _,same⟩
    · rw [ite_eq_right same] at ok
      exact ⟨.tail _ (ih ok).1,(ih ok).2⟩

theorem decoded {s : State} {j : Job} {l : Listener}
    (ok : decode s j = some l) : l ∈ s.listeners ∧ l.tag = j.1 := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | reaction cap link =>
    cases link with
    | cleanup _ => cases ok
    | thenPair yes no =>
      cases yes <;> cases no <;> try cases ok
      obtain ⟨member,same⟩ := found (cap := cap) (ls := s.listeners) ok
      exact ⟨member,by rw [Listener.tag,same]⟩
  | assimilate | forward | restore => cases ok

theorem handle_iff (s : State) (j : Job) (t : State) :
    handle s j = some t ↔
      ∃ l w, decode s j = some l ∧ respond s l j.2 = some w ∧ t = s.advance l j.2 w := by
  unfold handle
  constructor
  · intro h
    obtain ⟨l,found,h⟩ := bind_some h
    obtain ⟨w,called,h⟩ := bind_some h
    cases h
    exact ⟨l,w,found,called,rfl⟩
  · rintro ⟨l,w,found,called,rfl⟩
    rw [found]
    change (respond s l j.2 >>= _) = _
    rw [called]
    rfl

end JsProof.Test262.AsyncPromiseOrder
