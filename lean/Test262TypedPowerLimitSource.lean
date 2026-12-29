import Test262TypedInputRealm
import ObjectTypedReserve

/-!
Use the existing object-input machine up to its buffer request. The
argument has one ordinary numeric data property. The missing @@iterator
leads to LengthOfArrayLike and ToLength. No element access is performed
by these transitions, for any length read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrays.ObjectInput (Step prototype)
open TypedStaticGate (ordinary Memory)
open TypedStaticGate.Id (typed src customProto)
open ArraySearch (toLength truncate limit)

namespace ArrayLike

def value (n : Number) : V := .primitive (.number n)
def input (n : Number) := ordinary.put Assign.lengthKey (.fresh (value n))
def source (n : Number) := TypedInput.world (input n)
def allocated (n : Number) :=
  (source n).allocate (ConstructorRealm.instanceObject customProto)

-- Use only the ordinary call and length operations. The buffer gate
-- below handles actual resource errors, never unsupported attachment.
def ops := TypedInput.ops .invalid

structure Opened (e : Element) (n : Number) (count : Nat) : Prop where
  argument : (source n).node src = some (input n)
  created : ConstructorRealm.Created (prototype ops (source n)) typed (source n)
    (.normal (allocated n).1,(allocated n).2)
  iterator : Step ops e (allocated n).1 (allocated n).2
    (.source src Symbols.Constant.iterator.id) (allocated n).2 (.method src .undef)
  length : Step ops e (allocated n).1 (allocated n).2 (.method src .undef)
    (allocated n).2 (.build (.like src count))
  clamped : count = toLength (truncate n)
  capacity : (TypedArrays.ObjectInput.record e (allocated n).1 count (allocated n).2).capacity =
    .live (count * e.bytes)

theorem opened (e : Element) (n : Number) : Opened e n (toLength (truncate n)) := by
  refine ⟨rfl,ConstructorRealm.create_iff.mp rfl,?_,?_,rfl,rfl⟩
  · exact TypedArrays.ObjectInput.tick_iff.mp rfl
  · exact TypedArrays.ObjectInput.tick_iff.mp rfl

end ArrayLike
end JsProof.Test262.TypedPowerLimit
