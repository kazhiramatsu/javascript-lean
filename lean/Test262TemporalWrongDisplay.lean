import Test262TemporalWrongRows
import ObjectTag

/-!
The assertion message is evaluated before the tested function.
An options literal inherits Object.prototype.toString. Resolve both
symbol properties on its actual prototype chain. The fresh ordinary
literal has no built-in slots affecting the fallback Object tag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {fn : ObjectId} {x : Text}
open Objects.Conversion (toStringKey)

def optionObject (r : Realm) (x : Text) :=
  ({prototype := some r.objectProto} : Object).put (key "overflow") (.fresh (.primitive (.text x)))

def Printable (w : World S) (r : Realm) (fn : ObjectId) :=
  ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧
    o.own toStringKey = some (.data (.object fn) true false true) ∧ r.calls fn = true ∧
    o.own Tagging.tagKey = none ∧ o.own (.symbol 1) = none

theorem Printable.later (h : Printable w r fn) (ext : w.extendsHeap z) :
    Printable z r fn := by
  obtain ⟨o,node,ok⟩ := h
  exact ⟨o,(ext.2 _ _ node).1,ok⟩

theorem Example.printable (s : Site) (t : Target) :
    Printable (Example.world s t) (Example.realm s) 13 :=
  ⟨Example.ordinary,rfl,rfl,rfl,rfl,rfl,rfl⟩

def display (fn : ObjectId) (call : Calls S) : Conversion.Operations S where
  get h base k := Objects.get call h base k (.object base) 2
  callable _ v := decide (v = .object fn)
  call h method receiver args :=
    if method = .object fn ∧ args = [] then do
      let .object a := receiver | none
      let observed ← Objects.get call h a Tagging.tagKey receiver 2
      return observed.map (Tagging.render (Tagging.builtin false {}))
    else none

theorem plainPrint {o : Object} (h : Printable w r fn) (node : w.heap.node i = some o)
    (parent : o.prototype = some r.objectProto) (symbol : o.own (.symbol 1) = none)
    (name : o.own toStringKey = none) (tagKey : o.own Tagging.tagKey = none)
    (call : Calls S) :
    Conversion.Exotic.FromObject (display fn call) 1 w.heap i (some .string)
      (.normal (GeneratorMeta.str "[object Object]"),w.heap) := by
  obtain ⟨baseObj,base,last,method,_,noTag,noExotic⟩ := h
  have miss : (display fn call).get w.heap i (.symbol 1) = some (.normal .undef,w.heap) :=
    get_iff.mp ⟨_,.parent node symbol parent (.missing base noExotic last),.absent⟩
  have get : (display fn call).get w.heap i toStringKey = some (.normal (.object fn),w.heap) :=
    get_iff.mp ⟨_,.parent node name parent (.own base method),.data⟩
  have tag : Objects.get call w.heap i Tagging.tagKey (.object i) 2 = some (.normal .undef,w.heap) :=
    get_iff.mp ⟨_,.parent node tagKey parent (.missing base noTag last),.absent⟩
  have called : (display fn call).call w.heap (.object fn) (.object i) [] =
      some (.normal (GeneratorMeta.str "[object Object]"),w.heap) := by
    dsimp only [display]
    rw [ite_eq_left ⟨rfl,rfl⟩,tag]
    rfl
  exact .fallback miss rfl (.immediate (.called get (by exact decide_eq_true rfl) called))

theorem literalPrint (h : Printable w r fn) (node : w.heap.node i = some (optionObject r x))
    (call : Calls S) :
    Conversion.Exotic.FromObject (display fn call) 1 w.heap i (some .string)
      (.normal (GeneratorMeta.str "[object Object]"),w.heap) :=
  plainPrint h node rfl rfl rfl rfl call

end JsProof.Test262.TemporalWrong
