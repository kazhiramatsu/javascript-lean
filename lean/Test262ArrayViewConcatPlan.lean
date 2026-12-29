import Test262ArrayViewConcatSyntax
import Test262CompoundNumbers
import ObjectCompoundPower
import Test262TypedArrayResizeBytes

/-!
Build a reference modulus witness and check both rosters. The two
parallel lists must be exhausted at exactly the same iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedArrays (Element)
open Assignments (ascii)
open Arrays (maxLength)

open Objects.Compound.Power (Engine)
open TypedArrayResize (format)
open Compound.ArithmeticNumber (remainder)

def admissible (n : Nat) : Element → Option Nat → Bool
  | .uint8,some 8 | .uint16,some 16 | .uint32,some 32 => true
  | .float16,none => decide (n ≤ 2^11)
  | .float32,none => decide (n ≤ 2^24)
  | .float64,none => true
  | _,_ => false

def reference (m : Option Nat) : Engine :=
  fun _ _ => .ofNat (2^(m.getD 0))

def baseline (n : Nat) (e : Element) : Option Nat → Bool
  | none => true
  | some p =>
    let k := n % (2^p)
    decide (k < 256^(format e).width ∧
      remainder (.ofNat n) (.ofNat (2^p)) = some (.ofNat k))

def runs (n : Nat) : List Element → List (Option Nat) → Bool
  | [],[] => true
  | e::es,m::ms => admissible n e m && baseline n e m && runs n es ms
  | _,_ => false

def Program.roster (p : Program) (enabled : Bool) : List Element :=
  if p.feature && enabled then List.append p.classes [.float16] else p.classes

def Program.parameters (p : Program) (enabled : Bool) : List (Option Nat) :=
  if p.feature && enabled then List.append p.moduli [none] else p.moduli

def Program.Bounds (p : Program) :=
  0 < p.number ∧ p.number ≤ maxLength ∧ p.advertised ≤ maxLength ∧
    Nat.max p.expected 1 = p.advertised

def verify (p : Program) :=
  decide (0 < p.number ∧ p.number ≤ maxLength ∧ p.advertised ≤ maxLength ∧
    Nat.max p.expected 1 = p.advertised) &&
  runs p.number (p.roster false) (p.parameters false) &&
  runs p.number (p.roster true) (p.parameters true)
end JsProof.Test262.ArrayViewConcat
