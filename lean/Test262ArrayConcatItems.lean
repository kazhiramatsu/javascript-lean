import Test262ArrayConcatItemsRun

/-!
The helper, Script mode and formal parameters are checked together.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open Arguments.Selection (duplicate linked)


def verify (profile : Profile) (p : Program) :=
  decide (p.profile = some profile) && !(duplicate p.formals && p.directive) && p.run.isSome

def Passed (profile : Profile) (p : Program) :=
  p.profile = some profile ∧
  (∀ strict, profile.eligible strict → (strict || p.directive) = true → p.formals.Nodup) ∧
  ∃ z, p.Completed z

variable {p : Program} {profile : Profile}

theorem sound (ok : verify profile p = true) : Passed profile p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  have label := of_decide_eq_true c
  refine ⟨label,fun _ eligible => admitted label eligible d,?_⟩
  cases done : p.run with
  | none => rw [done] at b;cases b
  | some z => exact ⟨z,completed done⟩

def Pass (label : Profile) (strict : Bool) (effective : String) : Prop :=
  label.eligible strict ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed label p

theorem passBoth (covers : ∀ strict, profile.eligible strict)
    {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify profile p = true) (mode : Bool) : Pass profile mode (script mode src) :=
  ⟨covers mode,ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩

theorem passOne {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify .sloppy p = true) : Pass .sloppy false (script false src) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment lex false,parsed,sound ok⟩
end JsProof.Test262.ArrayConcatItems
