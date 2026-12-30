import Test262RegExpReceiver

/-! Dense array expressions evaluate left to right. Each empty object
or array gets a fresh identity. All other items are primitive values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings

inductive Element where
  | scalar (item : RegExpReceiver.Item)
  | blank
  | empty
  deriving Lean.ToExpr

def blankObject : Object := {prototype := some base}
def emptyArray := Arrays.build (some Family.array.proto) 0 []

def createOne (h : World) : Element → Option (Objects.Value × World)
  | .scalar x => if x.available h then some (x.value,h) else none
  | .blank => some (.object h.nodes.length,(h.allocate blankObject).2)
  | .empty => some (.object h.nodes.length,(h.allocate emptyArray).2)

inductive ElementValue (h : World) : Element → Objects.Value → World → Prop where
  | scalar {x : RegExpReceiver.Item} : x.Ready h → ElementValue h (.scalar x) x.value h
  | blank {t : World} : h.node i = none → t.node i = some blankObject →
      h.allocate blankObject = (i,t) → ElementValue h .blank (.object i) t
  | empty {t : World} : Arrays.literal (some Family.array.proto) [] = some emptyArray →
      h.node i = none → t.node i = some emptyArray →
      h.allocate emptyArray = (i,t) → ElementValue h .empty (.object i) t

theorem element (ok : createOne h e = some (v,t)) : ElementValue h e v t := by
  cases e with
  | scalar x =>
    rw [createOne] at ok
    split at ok
    next available => cases ok; exact .scalar (RegExpReceiver.Item.ready available)
    next => cases ok
  | blank => cases ok; exact .blank (h.allocate_fresh blankObject) (h.node_allocate _) rfl
  | empty => cases ok; exact .empty rfl (h.allocate_fresh emptyArray) (h.node_allocate _) rfl

def values (h : World) : List Element → Option (List Objects.Value × World)
  | [] => some ([],h)
  | x :: xs => do
    let (v,t) ← createOne h x
    let (vs,u) ← values t xs
    return (v :: vs,u)

inductive Evaluated : World → List Element → List Objects.Value → World → Prop where
  | nil : Evaluated h [] [] h
  | cons : ElementValue h x v t → Evaluated t xs vs u → Evaluated h (x :: xs) (v :: vs) u

theorem evaluated (ok : values h xs = some (vs,t)) : Evaluated h xs vs t := by
  induction xs generalizing h vs with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨⟨v,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨ys,z⟩,tail,rest⟩ := Assign.bind_some_iff.mp rest
    cases rest
    exact .cons (element hit) (ih tail)

def cursor (h : World) (vs : List Objects.Value) : Option (Indexed.World Unit) := do
  let obj ← Arrays.literal (some Family.array.proto) (vs.map some)
  let (i,next) := h.allocate obj
  guard (decide (Indexed.read next i RegExpReceiver.iterKey = some (.object RegExpReceiver.valuesId)))
  return Indexed.start next i .value

def Iterates (h : World) (vs : List Objects.Value) (w : Indexed.World Unit) :=
  ∃ obj, Arrays.literal (some Family.array.proto) (vs.map some) = some obj ∧
    let (i,next) := h.allocate obj
    h.node i = none ∧ next.node i = some obj ∧
      (∀ invoke, Get invoke next i RegExpReceiver.iterKey (.object i)
        next.nodes.length (.normal (.object RegExpReceiver.valuesId),next)) ∧
      w = Indexed.start next i .value

theorem iterates (ok : cursor h vs = some w) : Iterates h vs w := by
  obtain ⟨obj,lit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,path,rest⟩ := Assign.bind_some_iff.mp rest
  cases rest
  exact ⟨obj,lit,h.allocate_fresh obj,h.node_allocate obj,
    Indexed.get_data (of_decide_eq_true (GeneratorMeta.guarded path)),rfl⟩

end JsProof.Test262.StringGetMethod
