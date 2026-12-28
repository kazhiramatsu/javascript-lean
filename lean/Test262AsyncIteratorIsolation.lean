import Test262AsyncIteratorIsolationJobs

/-!
Pass establishes the indexed route, a successful comparison, a
quiescent reaction queue, and restored observable binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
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
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (World Ready Route Handler getV delivered success start listen check)
open AsyncIteratorCopy.Read (Parts)
open IteratorCells.Id (global expected repeated throwFn)

open AsyncIteratorCopy (closed settled settlement)

def valid (p : Program) (s : World) : Bool :=
  closed s && settled s 0 delivered && settled s 1 success && check s p.result &&
    untouched p.site s.extra.ready.heap &&
    decide (p.site.value s.extra.ready.heap = some p.site.saved)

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
    z.tasks.lookup 1 = some (.settled success) ∧ check z p.result = true ∧
    untouched p.site z.extra.ready.heap = true ∧ p.site.value z.extra.ready.heap = some p.site.saved := by
  obtain ⟨s,js,_,ran,_,v⟩ := proof
  unfold valid AsyncIteratorCopy.closed at v
  repeat rw [Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,empty⟩,compared⟩,calls⟩,result⟩,listener⟩,ok⟩,safe⟩,restored⟩ := v
  have noError : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,noError,compared,of_decide_eq_true calls,
    settlement result,settlement listener,ok,safe,of_decide_eq_true restored⟩


theorem original_value (ok : Passed p z) :
    ∀ call, Get call z.extra.ready.heap p.site.location p.site.property (.object p.site.location)
      z.extra.ready.heap.nodes.length (.normal p.site.saved,z.extra.ready.heap) :=
  Indexed.get_data (delivered_once ok).2.2.2.2.2.2.2.2

theorem inactive (ok : Passed p z) (patched : p.site = .next) :
    ∃ id, z.extra.ready.heap.extra.active = some (id,.array ⟨some source,.value,0⟩) := by
  have held := (delivered_once ok).2.2.2.2.2.2.2.1
  rw [patched] at held
  exact frozen held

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
end JsProof.Test262.AsyncIteratorIsolation
