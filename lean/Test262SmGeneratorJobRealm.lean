import Test262AsyncMetaRealm
import Test262GeneratorMetaFacts
import Test262AsyncGeneratorBrandSlots
import ObjectIteratorResult
import Test262AsyncPromise

/-!
The declaration and expression each allocate an async generator function. Both inherit the same constructor. The result object returned to a then handler has a fresh identity and ordinary own data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorJob
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto
  generatorCtor generatorProto generatorBase)
open AsyncGeneratorBrand (Phase Slots)

-- The shared allocator is used for zero-arity metadata only. The actual
-- body is stored separately in Program and interpreted by the async machine.
def declaration := (AsyncMeta.initial .plain).generator "f" {}
def literal := declaration.2.generator "" {}
def constructor := generatorCtor
def frame : GeneratorMeta.Frame := ⟨{},none,[]⟩
def started := GeneratorMeta.activation literal.2 frame (.object 12)
def iterator := 16
def slots (phase : Phase) : Slots :=
  {context := true, state := some phase, queue := true, brand := none}

structure Ready : Prop where
  fresh : declaration.1 ≠ literal.1
  identifier : declaration.2.data declaration.1 (key "name") = some (str "f")
  prototypeF : literal.2.parent declaration.1 = some (.object generatorBase)
  prototypeL : literal.2.parent literal.1 = some (.object generatorBase)
  reference : ∀ call, Get call literal.2.heap literal.1 (key "constructor") (.object literal.1) 2
    (.normal (.object constructor),literal.2.heap)
  eligible : (literal.2.role constructor).callable = true
  chain : literal.2.data constructor (key "prototype") = some (.object generatorBase)
  tested : literal.2.instanceTest (.object declaration.1) constructor = some true
  active : literal.2.beginCall declaration.1 frame = some started
  result : started.1 = .object iterator
  dormant : started.2.validator (.object iterator) = some (.start frame)
  valid : AsyncGeneratorBrand.validate none (some (slots .start)) = .normal ()
  inherited : ∀ call, Get call started.2.heap iterator (key "next") (.object iterator) 3
    (.normal (.object GeneratorMeta.Method.next.id),started.2.heap)

theorem ready : Ready :=
  ⟨by decide,rfl,rfl,rfl,fun _ => get_iff.mpr rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun _ => get_iff.mpr rfl⟩

def packaged (x : Text) :=
  IteratorResult.create started.2.heap objectProto (.primitive (.text x)) true

def Reads (x : Text) : Prop :=
  let (j,t) := packaged x
  IteratorResult.Created started.2.heap objectProto (.primitive (.text x)) true j t ∧
    ∀ call, Get call t j (key "then") (.object j) 2 (.normal .undef,t) ∧
      Get call t j (key "value") (.object j) 1 (.normal (.primitive (.text x)),t) ∧
      Get call t j (key "done") (.object j) 1 (.normal (flag true),t)

theorem fields (x : Text) : Reads x := by
  have made := IteratorResult.created started.2.heap objectProto (.primitive (.text x)) true
  exact ⟨made,fun call => ⟨get_iff.mpr rfl,made.reads call⟩⟩

end JsProof.Test262.SmGeneratorJob
