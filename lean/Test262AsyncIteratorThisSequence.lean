import Test262AsyncIteratorThisCall

/-!
Each awaited operation has no live external aliases, other jobs
or escaping wrapper objects. At a quiescent cut the next operation
reuses the local allocation layout. The lexical object, globalThis
and the unique Symbol keep their identities across those cuts. One
host subscriber is run after the last call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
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
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorConstruct (Active World Trace Event store ready pull write unit delivered)
open ArrayCallback (bindThis BindsThis)

def valid (c : Loop) (s : World) : Bool :=
  s.active.isNone && s.tasks.unhandled.isEmpty && AsyncIteratorConstruct.success s &&
    s.extra.reports.isEmpty && decide (s.extra.state.closes = 0) &&
    decide (s.extra.state.calls = expected c.values 0)

def Loop.run (c : Loop) (mode : Bool) : Option World := do
  let s ← c.start
  let t ← (c.engine mode).run s 48
  guard (valid c t)
  return t

def Loop.passed (mode : Bool) (c : Loop) := (c.run mode).isSome

def Segment (mode : Bool) (c : Loop) (t : World) : Prop :=
  ∃ s jobs, c.start = some s ∧ Reactions.Runs (c.engine mode) s jobs t ∧
    jobs.length ≤ 48 ∧ valid c t = true

variable {mode : Bool} {c : Loop} {s t : World}

theorem run_iff : c.run mode = some t ↔ Segment mode c t := by
  constructor
  · intro hit
    obtain ⟨s,made,ok⟩ := unpack hit
    obtain ⟨u,ran,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    obtain ⟨js,steps,bound⟩ := Reactions.Engine.sound ran
    exact ⟨s,js,made,steps,bound,guarded valid⟩
  · rintro ⟨s,js,made,ran,bound,ok⟩
    have run : (c.engine mode).run s 48 = some t := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl

theorem passed_iff : c.passed mode = true ↔ ∃ z, Segment mode c z := by
  rw [Loop.passed]
  constructor
  · intro ok
    cases hit : c.run mode with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Segment.unique (a : Segment mode c s) (b : Segment mode c t) : s = t :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Segment.quiet (a : Segment mode c t) :
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.extra.reports = [] ∧
      t.extra.state.closes = 0 ∧ t.extra.state.calls = expected c.values 0 := by
  obtain ⟨_,_,_,ran,_,ok⟩ := a
  unfold valid at ok
  repeat rw [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_,empty⟩,_⟩,host⟩,closes⟩,calls⟩ := ok
  have none : t.tasks.unhandled = [] := by
    cases e : t.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  have silent : t.extra.reports = [] := by
    cases e : t.extra.reports with
    | nil => rfl
    | cons => rw [e] at host;cases host
  exact ⟨ran.empty,none,silent,of_decide_eq_true closes,of_decide_eq_true calls⟩

theorem Segment.each {i x xs} (a : Segment mode c t) (got : c.values.drop i = x::xs) :
    (t.extra.state.calls.drop i).head? = some [ArrayFrom.index x,ArrayFrom.index i] := by
  rw [a.quiet.2.2.2.2,checked_element got,Nat.zero_add];rfl

def idle : AsyncIteratorReject.Assertion.Model AsyncIteratorConstruct.Input Event Trace :=
  ⟨{},fun _ _ _ => none,fun _ _ _ _ _ => none,some⟩

def Report : Prop :=
  ∃ s t, AsyncIteratorReject.Assertion.start idle [] = some s ∧
    (AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle idle)).run s 1 = some t ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.extra.reports = [[]]

theorem report : Report := ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

inductive Sequence (mode : Bool) : List Loop → Prop where
  | stop : Report → Sequence mode []
  | more {next tail world} : Segment mode next world → Sequence mode tail → Sequence mode (next::tail)

def runAll (mode : Bool) (cs : List Loop) := cs.all (Loop.passed mode)

theorem sequence_iff {cs} : runAll mode cs = true ↔ Sequence mode cs := by
  constructor
  · intro ok
    induction cs with
    | nil => exact .stop report
    | cons c cs ih =>
      rw [runAll,List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨t,hit⟩ := passed_iff.mp ok.1
      exact .more hit (ih ok.2)
  · intro ok
    induction ok with
    | stop => rfl
    | more ran _ ih =>
      rw [runAll,List.all_cons,Bool.and_eq_true]
      exact ⟨passed_iff.mpr ⟨_,ran⟩,ih⟩
end JsProof.Test262.AsyncIteratorThis
