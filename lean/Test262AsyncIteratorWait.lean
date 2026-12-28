import Test262AsyncIteratorWaitSpin

/-!
Success requires evidence of both suspensions, the resolver call,
the earlier .then watcher, the awaited constructor check, the final
flag observation and the completion report. Both modes share these
private cells and the same queue semantics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorWait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

open AsyncIteratorClose (World Event Attempt Trace)
open AsyncIteratorReject.Assertion (establish attach transfer)

def valid (p : Program) (s : World) : Bool :=
  let expected := AsyncIteratorReject.Assertion.Case.mk p.attempt p.expected .saved
  let st := s.extra.state
  AsyncIteratorReject.Assertion.complete [expected] s &&
    (st.resumed && st.observed && st.notified && decide (st.closes = 1))

def Program.run (p : Program) : Option World := do
  let s ← p.start
  let t ← p.engine.run s 64
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.start = some s ∧ Reactions.Runs p.engine s jobs t ∧
    jobs.length ≤ 64 ∧ valid p t = true

variable {p : Program} {z h : World}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨s,made,ok⟩ := unpack ok
    obtain ⟨t,run,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    obtain ⟨js,ran,bound⟩ := Reactions.Engine.sound run
    exact ⟨s,js,made,ran,bound,guarded valid⟩
  · rintro ⟨s,js,made,ran,bound,ok⟩
    have run : p.engine.run s 64 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl

theorem completion (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.reports = [[]] ∧
    z.extra.approvals = [p.expected] ∧ z.extra.state.resumed = true ∧
    z.extra.state.observed = true ∧ z.extra.state.notified = true ∧ z.extra.state.closes = 1 := by
  obtain ⟨_,_,_,ran,_,done⟩ := ok
  dsimp only [valid,AsyncIteratorReject.Assertion.complete] at done
  repeat rw [Bool.and_eq_true] at done
  obtain ⟨⟨⟨⟨_,empty⟩,reports⟩,approvals⟩,⟨⟨⟨resumed,seen⟩,notified⟩,closes⟩⟩ := done
  have quiet : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,quiet,of_decide_eq_true reports,
     of_decide_eq_true approvals,resumed,seen,notified,of_decide_eq_true closes⟩

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.AsyncIteratorWait
