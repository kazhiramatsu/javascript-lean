import Test262AsyncIteratorObserveJobs

/-!
The complete script verifies both arrays and the final host report.
Any unsupported observation, omitted comparison or unfinished request
prevents certification.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

open AsyncIteratorCopy (Handler delivered success)

def settled (s : World) (i : Nat) (x : Async.Outcome) : Bool :=
  match s.tasks.lookup i with
  | some (.settled out) => decide (out = x)
  | _ => false

theorem settlement {s i x} (ok : settled s i x = true) :
    s.tasks.lookup i = some (.settled x) := by
  unfold settled at ok
  split at ok
  · next out h => cases of_decide_eq_true ok;exact h
  · cases ok

def closed (s : World) : Bool :=
  s.active.isNone && !s.extra.ready.heap.extra.bad && s.tasks.unhandled.isEmpty &&
    s.extra.compared && decide (s.extra.calls = [[]])

def valid (p : Program) (s : World) : Bool :=
  closed s && settled s 0 delivered && settled s 1 success && check s p

def Program.run (p : Program) : Option World := do
  let s ← p.launch
  let t ← p.engine.run s 80
  guard (valid p t)
  return t

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (t : World) : Prop :=
  ∃ s jobs, p.launch = some s ∧ Reactions.Runs p.engine s jobs t ∧
    jobs.length ≤ 80 ∧ valid p t = true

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
    have run : p.engine.run s 80 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl

theorem delivered_once (proof : Passed p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.compared = true ∧
    z.extra.calls = [[]] ∧ z.tasks.lookup 0 = some (.settled delivered) ∧
    z.tasks.lookup 1 = some (.settled success) ∧ check z p = true := by
  obtain ⟨s,js,_,ran,_,v⟩ := proof
  unfold valid closed at v
  repeat rw [Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨_,empty⟩,compared⟩,calls⟩,result⟩,listener⟩,ok⟩ := v
  have noError : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,noError,compared,of_decide_eq_true calls,
    settlement result,settlement listener,ok⟩

theorem observed_arrays (proof : Passed p z) :
    ArrayContents z.extra.ready.heap z.extra.ready.target p.expected ∧
    ArrayContents z.extra.ready.heap logId (p.events.map Datum.text) :=
  arrays (delivered_once proof).2.2.2.2.2.2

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
end JsProof.Test262.AsyncIteratorObserve
