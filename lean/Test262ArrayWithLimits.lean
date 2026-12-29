import Test262ArrayWithLimitsCheck

/-!
Program evidence for ECMA-262 §23.1.3.39. A successful check includes
a proof that the exact power satisfies the premise, and a separate proof
for every implementation satisfying only the measured index condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayWithLimits
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take number Reader)
open ArrayPrepare.Read (raises)
open IteratorCells (Memory literal plain Elements)
open IteratorCells.Id (source arrayProto)
open TypedPowerLimit (Index target answer)
open ArraySearch (truncate toLength)
open Objects.Compound.Power (Engine ExactAt)

def verify (p : Program) :=
  p.any (fun c => c.idx.uses) && p.all Call.check

inductive Passed : Program → Prop where
  | all (uses : (p : Program).any (fun c => c.idx.uses) = true)
      (inputs : Objects.Compound.Power.Inputs 2 53)
      (calls : ∀ c ∈ p, Completed c) : Passed p

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  exact .all ok.1 TypedPowerLimit.inputs (fun c mem => completed (ok.2 c mem))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

end JsProof.Test262.ArrayWithLimits
