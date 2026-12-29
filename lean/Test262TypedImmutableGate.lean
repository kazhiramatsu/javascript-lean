import Test262TypedImmutableGateRun

/-!
The helper receives null and the explicit immutable-only selector.
All numeric and BigInt constructors run. The result is independent
of byte order, Float16 availability and the mutable factories present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access Method)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

def selected (f : Features) := f.factories.filter (fun x => decide (x = .immutable))

theorem selection {f : Features} (has : f.immutable = true) :
    selected f = [.immutable] := by
  obtain ⟨a,b,c⟩ := f
  change c = true at has
  cases has
  cases a <;> cases b <;> rfl

def Passed (p : Program) :=
  ∀ (flags : Features), flags.immutable = true → selected flags = [.immutable] ∧
    ∀ le enabled, Visits (Ran p le) (Family.all.elements enabled)

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  fun _ yes => ⟨selection yes,fun le _ => TypedArrayFamily.visits_iff.mpr fun e _ => runs ok le e⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedImmutableGate
