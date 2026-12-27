import Test262ClassBoxedSyntax

/-!
Ordinary Realm links for the focused observations. Symbol has a
construction capability for the heritage test. Entering its constructor
with a NewTarget is a separate operation that throws before conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def stringMethod := ObjectBox.initial.nodes.length
def trimMethod := stringMethod+1

def realm : World :=
  let h := (ObjectBox.initial.allocate (ObjectBox.functionObject 0)).2
  let t := (h.allocate (ObjectBox.functionObject 0)).2
  let proto := ObjectBox.prototype .string
  let linked := (proto.put (key "toString") (.data (.object stringMethod) true false true)).put
    (key "trim") (.data (.object trimMethod) true false true)
  t.setNode Brand.string.prototype linked

def prepare (b : Brand) (x : String) (h : World) : Option (Layout × World) := do
  let (parent,t) ← ClassBuild.extendsParent h b.ctor
  ClassBuild.build t x parent

def Prepared (b : Brand) (x : String) (h : World) (cls : Layout) (z : World) :=
  ∃ parent t, ClassDefinition.Selected (ClassBuild.base b.ctor) h
    (.object b.ctor) (.normal parent,t) ∧ ClassBuild.build t x parent = some (cls,z)

variable {b : Brand} {h z : World} {cls : Layout} {x : String}

theorem prepared_iff : prepare b x h = some (cls,z) ↔ Prepared b x h cls z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,base,made⟩ := unpack ok
    exact ⟨_,_,ClassBuild.extends_iff.mp base,made⟩
  · rintro ⟨_,_,base,made⟩
    exact repack (ClassBuild.extends_iff.mpr base) made

theorem symbol_distinction :
    PrimitiveConstruct.HasConstruct (.intrinsic .symbol) ∧
    ClassDefinition.Selected (ClassBuild.base Brand.symbol.ctor) realm
      (.object Brand.symbol.ctor) (.normal ⟨Brand.symbol.ctor,some Brand.symbol.prototype⟩,realm) ∧
    ∀ convert id args h, PrimitiveConstruct.enter convert .symbol (some id) args h =
      (.error .typeError,h) :=
  ⟨.symbol,ClassDefinition.select_iff.mp rfl,
    fun c id args h => PrimitiveConstruct.before_conversion c .symbol id args h⟩

theorem Prepared.target (ok : Prepared b x h cls z) :
    Get plain.calls z cls.ctor (key "prototype") (.object cls.ctor) z.nodes.length
      (.normal (.object cls.prototype),z) := by
  obtain ⟨parent,_,_,made⟩ := ok
  obtain ⟨_,_,_,ctor,_⟩ := ClassBuild.built made
  cases size : z.nodes.length with
  | zero =>
    have lt := Heap.node_lt ctor
    rw [size] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ =>
    have own : (ClassBuild.fn parent x cls.prototype).own (key "prototype") =
        some (.data (.object cls.prototype) false false false) := Object.own_put _ _ _
    exact ⟨_,.own ctor own,.data⟩
end JsProof.Test262.ClassBoxed
