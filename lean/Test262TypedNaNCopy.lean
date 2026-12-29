import Test262TypedNaNCopySlice
import Test262TypedNaNCopyWithin
import Test262TypedNaNCopyRead

/-!
Whole-byte tests on every floating constructor. The argument factory
is deliberately ignored by slice. The mutable copyWithin case uses
the factory, observes auto-length on a resized buffer and reads the
first byte projection only after the copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)

def exactProduct (factor : Nat) :=
  Compound.ArithmeticNumber.product (.ofNat count) (.ofNat factor) =
    some (.ofNat (count*factor))

theorem width {e : Element} (is : Float e) : exactProduct e.bytes := by
  unfold exactProduct
  rcases is with rfl | rfl | rfl <;> kernel_rfl

def verify : Program → Bool
  | .clone => decide (0 < count)
  | .duplicate factor offset first => decide (factor = 2 ∧ offset = 0 ∧ first = 0)

def Whole (p : Program) (e : Element) (f : Factory) :=
  Float e ∧ match p with
  | .clone => ∀ le, Slice e le
  | .duplicate factor offset first =>
      factor = 2 ∧ offset = 0 ∧ first = 0 ∧ exactProduct factor ∧
      exactProduct e.bytes ∧ ∀ le, Within e f le

def Program.roster (flags : Features) : Program → List Factory
  | .clone => flags.factories
  | .duplicate .. => factories .mutable flags

def Passed (p : Program) := Inputs ∧
  ∀ (flags : Features), flags.immutable = false → ∀ half, Cases (Whole p) half (p.roster flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  refine ⟨inputs,fun flags _ half => visits half ?_⟩
  intro f seen e is
  refine ⟨is,?_⟩
  cases p with
  | clone => exact slice is
  | duplicate factor offset first =>
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ok
    exact ⟨rfl,rfl,rfl,(by unfold exactProduct; kernel_rfl),width is,within (flags:=flags) is seen⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedNaNCopy
