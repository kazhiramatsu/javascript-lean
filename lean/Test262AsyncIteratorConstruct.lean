import Test262AsyncIteratorConstructJobs

/-!
Success records the whole queue run, all constructor and value
assertions, closure count and unique report to the host. Unsupported
cases and the reaction limit fail the certificate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

def Program.run (p : Program) : Option World := do
  let s ← p.start
  let t ← p.engine.run s 120
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.start = some s ∧ Reactions.Runs p.engine s jobs t ∧
    jobs.length ≤ 120 ∧ valid p t = true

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
    have run : p.engine.run s 120 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl


theorem completion (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.tasks.lookup 0 = some (.settled unit) ∧
    z.extra.reports = [[]] ∧ z.extra.approvals = p.body.approvals ∧
    z.extra.state.checked = p.body.successes ∧ z.extra.state.closes = expectedCloses p := by
  obtain ⟨_,_,_,ran,_,done⟩ := ok
  unfold valid at done
  repeat rw [Bool.and_eq_true] at done
  obtain ⟨⟨⟨⟨⟨⟨_,empty⟩,main⟩,reported⟩,approvals⟩,checked⟩,closes⟩ := done
  have quiet : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  have result : z.tasks.lookup 0 = some (.settled unit) := by
    unfold success at main
    cases found : z.tasks.lookup 0 with
    | none => rw [found] at main;cases main
    | some status =>
      rw [found] at main
      cases status with
      | pending => cases main
      | settled out => cases of_decide_eq_true main;rfl
  exact ⟨ran.empty,quiet,result,of_decide_eq_true reported,of_decide_eq_true approvals,
    of_decide_eq_true checked,of_decide_eq_true closes⟩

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

def verify (reversed : Bool) (p : Program) := decide (p.builder.values = reversed) && p.both

def Pass (reversed strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.builder.values = reversed ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {reversed : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify reversed p = true) (mode : Bool) : Pass reversed mode (script mode src) := by
  obtain ⟨ordered,ok⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨z,passed⟩ := check_iff.mp ok
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,of_decide_eq_true ordered,passed⟩
end JsProof.Test262.AsyncIteratorConstruct
