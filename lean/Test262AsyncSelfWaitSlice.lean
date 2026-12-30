import Test262AsyncSelfWaitRun

/-!
Splitting a replay does not change the executable semantics. Each segment consumes its specified queue prefix and hands its exact output to the next segment.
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

def segment (step : Reaction Label) : List Mark → State → Option State
  | [],s => some s
  | m::ms,s => do
    let (k,r)::rest := s.jobs.queue | none
    guard (mark k = m)
    guard (r = void)
    let t ← step k r (tail s rest)
    segment step ms t

theorem join {step xs s t}
    (left : segment step xs s = some t) (ys : List Mark) :
    follow step (xs ++ ys) s = follow step ys t := by
  induction xs generalizing s with
  | nil => cases left; rfl
  | cons m ms ih =>
    rw [List.cons_append,follow]
    rw [segment] at left
    cases q : s.jobs.queue with
    | nil => rw [q] at left; cases left
    | cons pair rest =>
      obtain ⟨k,r⟩ := pair
      rw [q] at left
      obtain ⟨_,seen,more⟩ := Assign.bind_some_iff.mp left
      obtain ⟨_,value,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨a,act,last⟩ := Assign.bind_some_iff.mp more
      change (guard (mark k = m) >>= fun _ => guard (r = void) >>= fun _ =>
        step k r (tail s rest) >>= fun u => follow step (ms ++ ys) u) = _
      rw [gate.mp seen,gate.mp value]
      have checked : (guard (m = m) : Option Unit) = some () := gate.mpr rfl
      rw [checked]
      have same := gate.mp value
      subst r
      change (step k void (tail s rest) >>= fun u => follow step (ms ++ ys) u) = _
      rw [act]
      exact ih last

def prefixJobs : List Mark := [.runDelay,.pass,.adopt]
def finalJobs : List Mark := [.relay,.compare,.finish]

def seed (strict : Bool) (first : Option (Nat × PendingState)) : Option (Nat × State) := do
  let (i,s) ← first
  let (j,b) ← begin strict s.world
  let _ ← isolate strict i s
  pure (j,b)

theorem finishable {strict p first j b}
    (ready : seed strict first = some (j,b))
    (out : (follow (resume strict p) (schedule p.iterations) b >>= clean j) = some ()) :
    (runFrom strict p first).isSome = true := by
  obtain ⟨⟨i,s⟩,start,rest⟩ := Assign.bind_some_iff.mp ready
  obtain ⟨⟨k,a⟩,init,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,one,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨u,trace,done⟩ := Assign.bind_some_iff.mp out
  rw [runFrom,start]
  change ((begin strict s.world >>= fun pair =>
    isolate strict i s >>= fun wait =>
      follow (resume strict p) (schedule p.iterations) pair.2 >>= fun v =>
        clean pair.1 v >>= fun _ => some (Final.mk i wait pair.1 v))).isSome = true
  rw [init]
  change ((isolate strict i s >>= fun wait =>
      follow (resume strict p) (schedule p.iterations) b >>= fun v =>
        clean j v >>= fun _ => some (Final.mk i wait j v))).isSome = true
  rw [one]
  change ((follow (resume strict p) (schedule p.iterations) b >>= fun v =>
        clean j v >>= fun _ => some (Final.mk i t j v))).isSome = true
  rw [trace]
  change ((clean j u >>= fun _ => some (Final.mk i t j u))).isSome = true
  rw [done]; rfl

end JsProof.Test262.AsyncSelfWait
