import Test262FunctionBuiltinPrototypeChecks

/-! Both annual inventories are concrete witnesses. For a different order
of names we quantify over the same independently specified sources. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

def check (p : Program) :=
  accepts p.proto realm 1 && constructors.all (constructor p.types) &&
    globals.all (asserts p.globalsExpected) && decide (lookupValue p.math = Value.undef)

def Verified (p : Program) :=
  (Value.undef = (.primitive .undef : V)) ∧
  Absent realm 1 ∧ Confirmed p.proto realm 1 ∧
  Visits constructors (Checked p.types) ∧
  Visits globals (fun m => Intrinsic m ∧ Confirmed p.globalsExpected (chain m) 4) ∧
  lookupValue p.math = Value.undef ∧
  (∀ keys fs, Inventory keys fs → Group keys fs) ∧
  (∀ version, Group (enumerated (inventory version)) (inventory version)) ∧
  (Number.ofNat 0).sameValue (.ofNat 0) = true

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨first,math⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,globals⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨proto,tags⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨rfl,function_proto,confirmed proto,constructors_ok tags,globals_ok globals,
    of_decide_eq_true math,fun _ _ range => surveyed range,fun v => surveyed (complete v),rfl⟩

end JsProof.Test262.FunctionBuiltinPrototype
