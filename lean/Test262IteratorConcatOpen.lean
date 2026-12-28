import Test262IteratorConcatOpenBox

/-!
Each source checks the original concatenation site, including the
phase of the first failure, against the complete set of assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session initial installed begin ask)

open IteratorFrom (each Executed each_iff)

def Program.run : Program → Option Memory
  | .invalid tests => each IteratorConcatOpen.invalid initial tests
  | .badResult tests => each openError initial tests
  | .order n before after v => IteratorConcatOpen.order n before after v
  | .raised => IteratorConcatOpen.raised
  | .boxed b => IteratorConcatOpen.boxed b

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : Memory) : Prop :=
  match p with
  | .invalid tests => Executed invalid initial tests z
  | .badResult tests => Executed openError initial tests z
  | .order n before after v =>
    ∃ a xs t, checked n before v = some (a,xs,t) ∧ rejected a t xs "TypeError" = some z ∧
      localValue z "getIterator" = some (.primitive after)
  | .raised => raised = some z
  | .boxed b => boxed b = some z

variable {p : Program} {z h : Memory}

theorem run_iff : p.run = some z ↔ Passed p z := by
  cases p with
  | invalid | badResult => exact each_iff
  | order n before after v =>
    refine ⟨ordered,?_⟩
    rintro ⟨_,_,_,made,failed,got⟩
    refine repack made (repack failed ?_)
    rw [decide_eq_true got]
    rfl
  | _ => rfl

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
end JsProof.Test262.IteratorConcatOpen
