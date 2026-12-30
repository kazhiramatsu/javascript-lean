import Test262SpeciesMetaProbe

/-! Two property-helper programs, one ending at the original symbol
and one with a real global var that stores the descriptor object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.SpeciesMeta
open Objects
open Values (Text Datum)
open PrimitiveHome (key address)
open Symbols (Constant)

inductive Program where
  | fixed (expect : Expected)
  | getter (binding : String) (target : Site) (expect : Expected)
  deriving Lean.ToExpr

def check : Program → Bool
  | .fixed f => constant f
  | .getter name site f => (probe name site f).isSome

def Verified : Program → Prop
  | .fixed f => Static f
  | .getter name site f => ∃ u, Probed name site f u

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | fixed f => exact observed ok
  | getter name site f =>
    change (probe name site f).isSome = true at ok
    cases result : probe name site f with
    | none => rw [result] at ok;cases ok
    | some u => exact ⟨u,probed result⟩

end JsProof.Test262.SpeciesMeta
