import Test262AsyncSelfWaitDelay

/-!
A return of a native promise queues adoption behind the already-scheduled first identity. If n is zero there is no such identity. The projected order is checked against the live queue, including every payload and the terminal empty queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfWait
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)
open AsyncSelfDone (tail real clean Completed)

inductive Mark where
  | runDelay | pass | adopt | relay | compare | finish
  deriving DecidableEq, Lean.ToExpr

def mark : Label → Mark
  | .runDelay _ => .runDelay
  | .pass _ => .pass
  | .adopt _ _ => .adopt
  | .relay _ _ => .relay
  | .compare _ => .compare
  | .finish _ => .finish

def schedule : Nat → List Mark
  | 0 => [.runDelay,.adopt,.relay,.compare,.finish]
  | n+1 => [.runDelay,.pass,.adopt] ++ List.replicate n .pass ++ [.relay,.compare,.finish]

theorem length (n : Nat) : (schedule n).length = n + 5 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [schedule,List.length_append,List.length_append,List.length_replicate]
    change 3 + n + 3 = n + 6
    rw [Nat.add_comm 3 n]

def follow (step : Reaction Label) : List Mark → State → Option State
  | [],s => if s.jobs.queue.isEmpty then some s else none
  | m::ms,s => do
    let (k,r)::rest := s.jobs.queue | none
    guard (mark k = m)
    guard (r = void)
    let t ← step k r (tail s rest)
    follow step ms t

inductive Ordered (step : Reaction Label) : List Mark → State → State → Prop where
  | nil (empty : s.jobs.queue = []) : Ordered step [] s s
  | run (head : s.jobs.queue = (k,void)::rest)
      (run : step k void (tail s rest) = some t) (later : Ordered step ms t u) :
      Ordered step (mark k :: ms) s u

theorem ordered {step ms s u} (ok : follow step ms s = some u) : Ordered step ms s u := by
  induction ms generalizing s with
  | nil =>
    cases eq : s.jobs.queue with
    | nil => rw [follow,eq] at ok;cases ok;exact .nil eq
    | cons => rw [follow,eq] at ok; cases ok
  | cons m ms ih =>
    rw [follow] at ok
    cases eq : s.jobs.queue with
    | nil => rw [eq] at ok; cases ok
    | cons job rest =>
      obtain ⟨k,r⟩ := job
      rw [eq] at ok
      obtain ⟨_,mk,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,value,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨t,act,last⟩ := Assign.bind_some_iff.mp more
      have val := gate.mp value
      subst r
      rw [← gate.mp mk]
      exact .run eq act (ih last)

theorem Ordered.fifo {step ms s u} (ok : Ordered step ms s u) : Fifo step s u := by
  induction ok with
  | nil q => exact .nil q
  | run h m _ ih => exact .run h m ih

theorem Ordered.unchanged {strict p ms s t} (ok : Ordered (resume strict p) ms s t) :
    t.world = s.world := by
  have step {k r a b} (job : resume strict p k r a = some b) : b.world = a.world := by
    cases k with
    | runDelay dst =>
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp job
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨u,seed,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨i,v⟩,steps,last⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,_,seeded⟩ := Assign.bind_some_iff.mp seed
      cases seeded;cases last
      exact (linked steps).unchanged.1
    | pass dst | adopt dst src =>
      obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp job
      cases last;rfl
    | relay dst unused =>
      obtain ⟨_,call,last⟩ := Assign.bind_some_iff.mp job
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp call
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp last
      cases done;cases rest;rfl
    | compare dst =>
      obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp (comparison job).2.2
      cases last;rfl
    | finish dst =>
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp job
      obtain ⟨_,call,last⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,_,ret⟩ := Assign.bind_some_iff.mp call
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp last
      cases done;cases ret;rfl
  induction ok with
  | nil => rfl
  | run _ act _ ih =>
    have change := step act
    exact ih.trans change

end JsProof.Test262.AsyncSelfWait
