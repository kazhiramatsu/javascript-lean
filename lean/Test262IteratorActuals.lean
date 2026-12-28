import Test262IteratorActualsRun

/-!
The function inherits strict mode from its caller or from an
exact directive. Bind a proof to the requested Script mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorActuals
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (State Method initial invoke base layout move ordinary replace observe)
open Objects.Arguments (Binding visible)
open Assign (lengthKey indexKey)

def Program.effective (p : Program) (outer : Bool) := {p with strict := outer || p.strict}

def Program.check (p : Program) (outer : Bool) := (p.effective outer).run.isSome

theorem outer_strict (p : Program) (x : Formal) :
    ((p.effective true).params.atName x).linked = false :=
  (materialized (p.effective true) x).2

theorem by_directive (p : Program) (x : Formal) :
    ((p.effective false).params.atName x).linked = !p.strict :=
  (materialized (p.effective false) x).2

theorem check_iff {p : Program} {strict} :
    p.check strict = true ↔ ∃ z, Passed (p.effective strict) z := by
  rw [Program.check]
  constructor
  · intro ok
    cases ran : (p.effective strict).run with
    | none => rw [ran] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp ran⟩
  · rintro ⟨_,yes⟩
    rw [run_iff.mpr yes];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Passed (p.effective strict) z

theorem pass {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex strict,read,ran⟩
end JsProof.Test262.IteratorActuals
