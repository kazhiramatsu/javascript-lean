import Test262AsyncIteratorThenableObserve

/-!
A certificate includes the whole FIFO execution and all helper
observations, even a detached constructor test. The explicit cleanup
profile reports a rejection and preserves its argument count.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

def result (s : World) (id : Nat) : Option Async.Outcome :=
  match s.tasks.lookup id with
  | some (.settled o) => some o
  | _ => none

def Check.reports : Check → List (List Async.Value)
  | .cleanup _ => [[.scalar .undef]]
  | _ => [[]]

def Check.outcome : Check → Async.Outcome
  | .cleanup _ => emptyThrow
  | _ => unit

def Check.final : Check → Nat
  | .cleanup _ => 1
  | _ => 0

def Program.calls (p : Program) :=
  if p.request.source.behavior.isSome then 1 else 0

def observed (p : Program) (s : World) : Bool :=
  match p.check with
  | .rejects ctor place =>
    AsyncIteratorReject.Assertion.complete [⟨p.request,ctor,place⟩] s
  | .cleanup _ => s.extra.state.compared && decide (result s 1 = some emptyThrow)
  | .count _ | .identity => s.extra.state.compared && decide (result s 1 = some delivered)

def valid (p : Program) (s : World) : Bool :=
  s.active.isNone && s.tasks.unhandled.isEmpty &&
    decide (s.extra.reports = p.check.reports) &&
    decide (result s 0 = some p.check.outcome) &&
    decide (s.extra.state.fetched = p.calls) &&
    decide (s.extra.state.invoked = p.calls) &&
    decide (s.extra.state.closed = p.check.final) && observed p s

def Program.run (p : Program) : Option World := do
  let s ← p.start
  let t ← engine.run s 64
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.start = some s ∧ Reactions.Runs engine s jobs t ∧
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
    have run : engine.run s 64 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl


theorem completion (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.reports = p.check.reports ∧
    result z 0 = some p.check.outcome ∧ z.extra.state.fetched = p.calls ∧
    z.extra.state.invoked = p.calls ∧ z.extra.state.closed = p.check.final ∧
    observed p z = true := by
  obtain ⟨_,_,_,ran,_,valid⟩ := ok
  dsimp only [AsyncIteratorThenable.valid] at valid
  repeat rw [Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨_,empty⟩,reports⟩,main⟩,got⟩,calls⟩,closes⟩,checked⟩ := valid
  have quiet : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,quiet,of_decide_eq_true reports,of_decide_eq_true main,
    of_decide_eq_true got,of_decide_eq_true calls,of_decide_eq_true closes,checked⟩

theorem Passed.cleanup {n} (ok : Passed p z) (kind : p.check = .cleanup n) :
    result z 1 = some emptyThrow ∧ result z 0 = some emptyThrow ∧
    z.extra.reports = [[.scalar .undef]] ∧ z.extra.reports ≠ [[]] ∧
    z.extra.state.closed = 1 ∧ z.extra.state.compared = true := by
  obtain ⟨_,_,host,main,_,_,count,obs⟩ := completion ok
  unfold observed at obs
  rw [kind] at host main count obs
  obtain ⟨comp,sub⟩ := Bool.and_eq_true_iff.mp obs
  exact ⟨of_decide_eq_true sub,main,host,by rw [host];exact of_decide_eq_true rfl,count,comp⟩

theorem Passed.once (ok : Passed p z) (isObject : p.request.source.behavior.isSome = true) :
    z.extra.state.fetched = 1 ∧ z.extra.state.invoked = 1 := by
  obtain ⟨_,_,_,_,read,call,_⟩ := completion ok
  rw [Program.calls,isObject] at read call
  exact ⟨read,call⟩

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

def verify (kind : Profile) (p : Program) := decide (p.check.profile = kind) && p.both

def Pass (kind : Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.check.profile = kind ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {kind : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify kind p = true) (mode : Bool) : Pass kind mode (script mode src) := by
  obtain ⟨ordered,ok⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨z,passed⟩ := check_iff.mp ok
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,of_decide_eq_true ordered,passed⟩
end JsProof.Test262.AsyncIteratorThenable
