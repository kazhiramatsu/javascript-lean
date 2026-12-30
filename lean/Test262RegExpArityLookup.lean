import Test262RegExpFlagViews
import Test262Globals

/-! RegExp.length is taken from the intrinsic signature table.
The global binding and inherited constructor field designate the
same function. Reading either property cannot mutate this realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpArity
open Objects
open TypedArrayBrands (Tokens Reader)
open RegExpModifier (Source)
open RegExpFlagViews (create Created created native)
open RegExpIterator (globalId)
open StringMatchIterator (ctor)
open StringFlags (prototype)
open StringScripts (World State)
open PrimitiveHome (key)

def arity := (JsProof.Test262.Properties.intrinsicArity "RegExp").getD 0
def n (k : Nat) : Objects.Value := .primitive (.number (.ofNat k))

def functionLength : Descriptor := .data (n arity) false false true

def initial : StringFlags.Realm :=
  let r := RegExpFlagViews.initial
  let c := (r.heap.node ctor).getD {}
  ⟨r.heap.setNode ctor (c.put Assign.lengthKey functionLength),r.scope⟩

structure Standard (h : World) : Prop where
  globalPath : ∃ o, h.node globalId = some o ∧ o.own (key "RegExp") = some (BoxedBrand.link ctor)
  parent : ∃ o, h.node prototype = some o ∧ o.own (key "constructor") = some (BoxedBrand.link ctor)
  size : ∃ o, h.node ctor = some o ∧ o.own Assign.lengthKey = some functionLength

theorem standard : Standard initial.heap := by
  exact ⟨⟨(initial.heap.node globalId).getD {},rfl,rfl⟩,
    ⟨(initial.heap.node prototype).getD {},rfl,rfl⟩,⟨(initial.heap.node ctor).getD {},rfl,rfl⟩⟩

theorem signature : JsProof.Test262.Properties.intrinsicArity "RegExp" = some arity ∧
    arity = 2 ∧ arity ≤ ArraySearch.limit := ⟨rfl,rfl,by decide⟩

theorem preserved (ok : Standard r.heap) (made : Created r s i u) : Standard u.heap := by
  obtain ⟨⟨g,a,b⟩,⟨p,c,d⟩,⟨fn,e,f⟩⟩ := ok
  exact ⟨⟨g,made.frame _ _ a,b⟩,⟨p,made.frame _ _ c,d⟩,⟨fn,made.frame _ _ e,f⟩⟩

theorem global_read (ok : Standard h) :
    IntrinsicOwn.Reads h globalId (key "RegExp") (.object ctor) := by
  obtain ⟨o,a,b⟩ := ok.globalPath
  exact IntrinsicOwn.reads a b

theorem inherited (ok : Standard r.heap) (made : Created r s i u) (call : Calls State) :
    Get call u.heap i (key "constructor") (.object i) 2 (.normal (.object ctor),u.heap) := by
  obtain ⟨o,a,b⟩ := (preserved ok made).parent
  exact ⟨_,.parent made.own rfl rfl (.own a b),Objects.Read.data⟩

theorem length_read (ok : Standard h) : IntrinsicOwn.Reads h ctor Assign.lengthKey (n arity) := by
  obtain ⟨o,a,b⟩ := ok.size
  exact IntrinsicOwn.reads a b

end JsProof.Test262.RegExpArity
