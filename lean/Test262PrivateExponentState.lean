import Test262PrivateExponentRead

/-!
The update site, eventual storage site and readback method are sampled independently. The captured setter writes a different private field and leaves the getter returning its old literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrivateExponent
open Values (Datum Number)
open Objects
open Objects.Compound.Power (Engine number ExactAt Inputs withEngine)
open Classes (Address)
open CompoundPrivate (HeapState)
open GeneratorMeta (unpack repack guarded)

def origin (p : Program) : Address × HeapState :=
  p.expand.make.getD (⟨0,0,""⟩,Classes.empty)

def address (p : Program) := (origin p).1
def heap (p : Program) := (origin p).2

def sink (p : Program) : Address :=
  {address p with label := match p with | .data => "field" | .capture => "setterCalledWith"}

def after (p : Program) (v : Number) : HeapState :=
  Classes.putSlot (heap p) (sink p) (.field (.number v))

theorem made (p : Program) : p.expand.make = some (address p,heap p) := by
  cases p <;> rfl

theorem installed (p : Program) : p.expand.Installed (address p) (heap p) :=
  CompoundPrivate.make_iff.mp (made p)

theorem read (p : Program) :
    CompoundPrivate.read (heap p) (address p) = some (.normal (number 10),heap p) := by
  cases p <;> rfl

theorem written (p : Program) (v : Number) :
    CompoundPrivate.write p.expand.member (heap p) (address p) (.primitive (.number v)) =
      some (.normal (),after p v) := by
  cases p <;> rfl

theorem stored (p : Program) (v : Number) :
    Classes.findSlot (after p v) (sink p) = some (.field (.number v)) :=
  Classes.find_put ..

theorem other_slot (p : Program) (v : Number) {a : Address} (other : a ≠ sink p) :
    Classes.findSlot (after p v) a = Classes.findSlot (heap p) a :=
  Classes.find_other _ other _

theorem readback (p : Program) (v : Number) :
    CompoundPrivate.savedField (after p v) (address p) p.expand.member =
      some (.normal (.primitive (.number v)),after p v) := by
  cases p <;> rfl

theorem same_getter (v : Number) :
    CompoundPrivate.read (after .capture v) (address .capture) =
      some (.normal (number 10),after .capture v) := by rfl

theorem new_value (v : Number) :
    CompoundPrivate.read (after .data v) (address .data) =
      some (.normal (.primitive (.number v)),after .data v) := by rfl

end JsProof.Test262.PrivateExponent
