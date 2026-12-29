import ObjectStringRawEffects
import Test262StringCodes

/-! Specialize String.raw to the ordinary-object String realm.
Null and undefined fail ToObject. Other primitive boxes for the main
receiver or raw bag are outside the source fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringRaw
open Objects
open StringScripts (World State proto getter)
open PrimitiveHome (key)
open Values (Number Text)

def initial : World :=
  let h := StringCodes.initial
  let ctor := (h.node 35).getD {}
  let t := h.setNode 35 (ctor.put (key "raw") (BoxedBrand.link 40))
  { t with nodes := t.nodes ++ [GeneratorMeta.fn 38 "raw" 1] }

def select (h : World) : Option World := do
  let a ← StringCodes.ref h 34 (key "String") 35
  StringCodes.ref a 35 (key "raw") 40

def Selected (h t : World) :=
  Properties.Method.mk ["String"] "raw" "raw" 1 ∈ Properties.standard "String" ∧
    ∃ a, Get getter h 34 (key "String") (.object 34) 3 (.normal (.object 35),a) ∧
      Get getter a 35 Objects.StringRaw.rawKey (.object 35) 3 (.normal (.object 40),t)

theorem selected (ok : select h = some t) : Selected h t := by
  obtain ⟨a,first,second⟩ := Assign.bind_some_iff.mp ok
  exact ⟨StringPosition.listed 2 rfl, a,StringCodes.referenced first,StringCodes.referenced second⟩

theorem installed : Selected initial initial := selected rfl

def convert (h : World) (v : Objects.Value) :=
  (Strings.toNumber StringCalls.ops h v).map (Outcome.map ArraySearch.truncate)

def ops : Objects.StringRaw.Ops State where
  base := ArraySearch.ordinary getter (fun _ _ => none) convert
  text := Strings.toText StringCalls.ops

theorem read_iff : ops.base.get h i k = some out ↔
    Get getter h i k (.object i) h.nodes.length out := get_iff.symm

theorem text_iff : ops.text h v = some out ↔
    Strings.Coerced StringCalls.ops h v .string StringCalls.ops.codec.asText out :=
  Strings.coerce_iff

theorem measured (ok : ArrayJoin.measure ops h i = some (.normal n,t)) :
    ∃ v a x, Get getter h i Assign.lengthKey (.object i) h.nodes.length (.normal v,a) ∧
    StringCodes.Converted StringCalls.ops a v (.normal x,t) ∧
    n = ArraySearch.toLength (ArraySearch.truncate x) ∧ n ≤ ArraySearch.limit := by
  obtain ⟨⟨c,a⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal v =>
    obtain ⟨⟨d,b⟩,cast,done⟩ := Assign.map_some rest
    obtain ⟨⟨r,u⟩,ran,off⟩ := Assign.map_some cast
    cases r with
    | typeError | throwValue => cases off; cases done
    | normal x =>
      cases off
      cases done
      exact ⟨v,a,x,read_iff.mp got,Strings.coerce_iff.mp ran,rfl,ArraySearch.length_bounded _⟩

end JsProof.Test262.StringRaw
