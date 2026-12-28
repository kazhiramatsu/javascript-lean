import Test262AsyncIteratorCloseEffects

/-!
Complete reaction histories establish both the constructor check and
the post-assertion observation at the correct point. The budget does
not certify any outstanding job. An exported case theorem binds both
script modes to their byte-exact source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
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

abbrev Tokens := Lex.Tokens

def Program.returns (p : Program) : Nat :=
  match p.assertion.subject.source with
  | .custom _ => 1
  | .literal .. => 0

def verified (p : Program) (s : World) : Bool :=
  let st := s.extra.state
  st.started && st.resumed && st.observed && decide (st.closes = p.returns)

def Program.run (p : Program) : Option World := do
  let t ← AsyncIteratorReject.Assertion.run model [p.assertion]
  guard (verified p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (s : World) :=
  AsyncIteratorReject.Assertion.Passed model [p.assertion] s ∧ verified p s = true

variable {p : Program} {z h : World}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨t,ran,rest⟩ := unpack ok
    obtain ⟨_,test,rest⟩ := unpack rest
    cases rest
    exact ⟨AsyncIteratorReject.Assertion.run_iff.mp ran,guarded test⟩
  · rintro ⟨ran,ok⟩
    refine repack (AsyncIteratorReject.Assertion.run_iff.mpr ran)
      (repack (x:=()) ?_ rfl)
    rw [ok];rfl

theorem complete (ok : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.reports = [[]] ∧
    z.extra.approvals = [p.assertion.expected] ∧ z.extra.state.resumed = true ∧
    z.extra.state.observed = true ∧ z.extra.state.closes = p.returns := by
  obtain ⟨ran,correct⟩ := ok
  obtain ⟨empty,quiet,done,approved⟩ := ran.effects
  dsimp only [verified] at correct
  repeat rw [Bool.and_eq_true] at correct
  exact ⟨empty,quiet,done,approved,correct.1.1.2,correct.1.2,of_decide_eq_true correct.2⟩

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
end JsProof.Test262.AsyncIteratorClose
