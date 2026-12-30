import Test262IntlLegacyRealm

/-!
Object.defineProperty processes the get method in the descriptor bag
as an ordinary callable value. It can shadow the read-only inherited
@@hasInstance property. The negative control reads the new getter
and allocates a Test262Error instead of reporting a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacy
open Values Objects


open Intl.Legacy (Family)
open IntlConstruction (root ctor proto symbolCtor constructor)
open GeneratorMeta (key Store)
open ConstructorRealm (instanceObject)

def bag := IntlConstruction.plain.put (key "get") (.fresh (.object poisonId))
def attr : Properties.Fields := {getter:=some (some poisonId)}
def hook : Properties.Hooks Unit := ⟨poison,fun _ i => decide (i = poisonId)⟩
def receiver (f : Family) (literal : Bool) := if literal then withReceiver f else setup f
def attrs (f : Family) (literal : Bool) := ((receiver f literal).allocate bag).2
def poisoned (f : Family) :=
  (constructor f.service).put hasKey (.accessor (some poisonId) none false false)
def dirty (f : Family) (literal : Bool) := (attrs f literal).setNode ctor (poisoned f)

structure Shadow (f : Family) (literal : Bool) : Prop where
  before : Ready f
  converted : Properties.Converts hook (receiver f literal).nodes.length 3
    (attrs f literal) {} Properties.order (.normal attr,attrs f literal)
  applied : Properties.Applies .object (attrs f literal) ctor hasKey attr
    (.normal (.object ctor),dirty f literal)
  result : Properties.defineProperty .object hook (attrs f literal) 3 (.object ctor)
    hasKey (.object (receiver f literal).nodes.length) =
      some (.normal (.object ctor),dirty f literal)
  raises : Get poison (dirty f literal) ctor hasKey (.object ctor) 1
    (.throwValue (.object (dirty f literal).nodes.length),
      ((dirty f literal).allocate (instanceObject errorProto)).2)

theorem shadow (f : Family) (literal : Bool) : Shadow f literal := by
  refine ⟨ready f,Properties.convert_iff.mp ?_,Properties.applyOne_iff.mp ?_,?_,get_iff.mpr ?_⟩
  · cases literal <;> rfl
  · cases literal <;> cases f <;> rfl
  · cases literal <;> cases f <;> rfl
  · cases literal <;> cases f <;> rfl

end JsProof.Test262.IntlLegacy
