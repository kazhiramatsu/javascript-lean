import Test262Reflexivity
import Test262TypedRABMapSpecies

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABMapSpecies.Checks
open Objects Values


def missing := List.replicate 4 Datum.undef
def mixed := [Datum.number (.ofNat 0),.number (.ofNat 1),.undef,.undef]
def written := (List.range 4).map (Datum.number ∘ Number.ofNat)

example : Scenario.check ⟨true,true,3,missing⟩ = true := by kernel_rfl
example : Scenario.check ⟨false,true,2,mixed⟩ = true := by kernel_rfl
example : Scenario.check ⟨true,true,2,mixed⟩ = false := by kernel_rfl
example : Scenario.check ⟨false,true,8,written⟩ = true := by kernel_rfl
example : Scenario.check ⟨false,false,8,written⟩ = false := by kernel_rfl
example : Scenario.check ⟨false,true,9,written⟩ = false := by kernel_rfl
example : (grouped [.run ⟨false,true,2,mixed⟩]).isSome = false := by kernel_rfl
example : (grouped [.header,.header]).isSome = false := by kernel_rfl
example : response (shape .bigInt64 true) = some (.primitive (.big 0)) := by kernel_rfl
example : response (shape .float16 true) = some (.primitive (.number .posZero)) := by kernel_rfl

def words (s : String) : Bool :=
  match lexAll s with
  | .ok t => (KeyedTable.Read.take [.word "typeof",.word "x",.word "==",
      .str (Assignments.ascii "bigint"),.word "||",.word "x"] t).isSome
  | _ => false
example : words "typeof x=='bigint'||x" = true := by kernel_rfl
example : words "typeof x==='bigint'||x" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABMapSpecies.Staged.passBoth
#print axioms JsProof.Test262.TypedRABMapSpecies.passBoth
#print axioms JsProof.Test262.TypedRABMapSpecies.unique
#print axioms JsProof.Test262.TypedRABMapSpecies.actual
end JsProof.Test262.TypedRABMapSpecies.Checks
