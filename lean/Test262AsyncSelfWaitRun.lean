import Test262AsyncSelfWaitOrder
import Test262AsyncSelfThrowRun

/-!
Disjoint private promise identities share the same observable store. Before the timer queue starts, exactly one earlier adoption job runs. It queues nothing and makes no world change. Later jobs only read the shared store.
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

theorem attached {src k s i t} (ok : attach src k s = some (i,t)) : t.world = s.world := by
  obtain ⟨_,sub,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,registered⟩ := Assign.bind_some_iff.mp sub
  cases registered; cases last; rfl

theorem started {strict h i s} (ok : begin strict h = some (i,s)) : s.world = h := by
  obtain ⟨id,_,rest⟩ := (Assign.bind_some_iff (x := fetch strict "delay" h)).mp ok
  cases id <;> try cases rest; done
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,u⟩,delay,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨k,v⟩,check,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp rest
  exact (attached last).trans ((attached check).trans (attached delay))

theorem Ordered.finalCount {strict p ms s t} (ok : Ordered (resume strict p) ms s t)
    (seen : Mark.compare ∈ ms) : fetch strict "doneCalls" t.world = some (num p.expected) := by
  induction ok with
  | nil => cases seen
  | run head act later ih =>
    rcases List.mem_cons.mp seen with eq | member
    ·
      rename_i a k rest b u labels
      cases a <;> try cases eq; done
      have value := (comparison act).2.1
      have eq := (Ordered.run head act later).unchanged
      rw [eq]
      exact value
    · exact ih member

theorem includes (n : Nat) : Mark.compare ∈ schedule n := by
  cases n with
  | zero => exact .tail _ (.tail _ (.tail _ (.head _)))
  | succ n =>
    rw [schedule]
    exact List.mem_append_right _ (.tail _ (.head _))

structure Final where
  observed : Nat
  waiting : PendingState
  finished : Nat
  active : State

def runFrom (strict : Bool) (p : Program) (first : Option (Nat × PendingState)) : Option Final := do
  let (i,s) ← first
  let (j,b) ← begin strict s.world
  let t ← isolate strict i s
  let u ← follow (resume strict p) (schedule p.iterations) b
  clean j u
  pure ⟨i,t,j,u⟩

def run (strict : Bool) (p : Program) : Option Final := runFrom strict p (waiting strict)

def ExecutionFrom (strict : Bool) (t : Final) (p : Program) (first : Option (Nat × PendingState)) : Prop :=
  ∃ s b, first = some (t.observed,s) ∧
    begin strict s.world = some (t.finished,b) ∧ Prefix strict t.observed s t.waiting ∧
    Ordered (resume strict p) (schedule p.iterations) b t.active ∧ Completed t.finished t.active

theorem executed_from {strict p t first} (ok : runFrom strict p first = some t) : ExecutionFrom strict t p first := by
  obtain ⟨⟨i,s⟩,wait,rest⟩ := (Assign.bind_some_iff (x := first)).mp ok
  obtain ⟨⟨j,b⟩,init,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,jobs,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,endTest,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨s,b,wait,init,isolated one,ordered jobs,AsyncSelfDone.completed endTest⟩

def Execution (strict : Bool) (t : Final) (p : Program) : Prop :=
  ExecutionFrom strict t p (waiting strict)

theorem executed {strict p t} (ok : run strict p = some t) : Execution strict t p :=
  executed_from (first := waiting strict) ok

theorem Execution.checkpoint {strict p t} (ok : Execution strict t p) :
    Silent strict t.observed t.waiting ∧ t.active.world = t.waiting.world ∧
    fetch strict "doneCalls" t.active.world = some (num 0) ∧
    fetch strict "doneCalls" t.active.world = some (num p.expected) ∧
    t.active.host = [[.undef]] ∧ t.active.jobs.queue = [] ∧
    ∀ ticks, drain (AsyncSelfThrow.resume strict) ticks t.waiting = some t.waiting := by
  obtain ⟨s,b,_,init,⟨_,_,_,same,quiet⟩,jobs,done⟩ := ok
  have eq := jobs.unchanged.trans ((started init).trans same.symm)
  exact ⟨quiet,eq,by rw [eq]; exact quiet.2.2.2.2.1,
    jobs.finalCount (includes _),done.2.2.1,done.1,fun ticks => (quiet.stable _ ticks).1⟩
def Runs (p : Program) := ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p

def approved (p : Program) :=
  ((run false p).isSome && (run true p).isSome)

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true]
  exact ⟨fun ⟨f,t⟩ s => by cases s;exact complete.mp f;exact complete.mp t,
    fun ok => ⟨complete.mpr (ok false),complete.mpr (ok true)⟩⟩

end JsProof.Test262.AsyncSelfWait
