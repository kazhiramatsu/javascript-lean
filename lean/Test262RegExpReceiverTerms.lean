import Test262RegExpReceiverRealm

/-! The only reads in the array literal are undefined or an own
well-known symbol constant. Both resolve before iterator creation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReceiver
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method primitive Rejects)
open SpeciesMeta (Family World root base fnProto symbol sees seen refers)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open Values (Datum)

inductive Item where
  | datum (d : Datum)
  | wellKnown (c : Constant)
  deriving Lean.ToExpr

def Item.value : Item → Objects.Value
  | .datum d => .primitive d
  | .wellKnown c => .symbol c.id

def Item.available (h : World) : Item → Bool
  | .datum .undef => sees h root (key "undefined") .undef
  | .datum _ => true
  | .wellKnown c => sees h root (key "Symbol") (.object symbol) &&
    sees h symbol (key c.name) (.symbol c.id)

def Item.Ready (h : World) : Item → Prop
  | .datum .undef => Reads h root (key "undefined") .undef
  | .datum _ => True
  | .wellKnown c => Reads h root (key "Symbol") (.object symbol) ∧
    Reads h symbol (key c.name) (.symbol c.id)

theorem Item.ready {x : Item} (ok : x.available h = true) : x.Ready h := by
  cases x with
  | datum d => cases d <;> first | exact True.intro | exact seen ok
  | wellKnown c =>
    obtain ⟨obj,id⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨seen obj,seen id⟩

theorem ready_all {items : List Item} (ok : items.all (Item.available h) = true) :
    ∀ x ∈ items, x.Ready h := by
  induction items with
  | nil => intro _ mem; cases mem
  | cons y ys ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x mem
    cases mem with
    | head => exact Item.ready head
    | tail _ prior => exact ih tail _ prior

structure Program where
  name : String
  items : List Item
  method : Method
  expectTypeError : Bool
  deriving Lean.ToExpr

def Program.values (p : Program) := p.items.map Item.value

def create (h : World) (p : Program) : Option (Indexed.World Unit) := do
  guard (p.items.all (Item.available h))
  let obj ← Arrays.literal (some Family.array.proto) (p.values.map some)
  let (i,next) := h.allocate obj
  guard (decide (Indexed.read next i iterKey = some (.object valuesId)))
  return Indexed.start next i .value

def Created (h : World) (p : Program) (w : Indexed.World Unit) :=
  (∀ item ∈ p.items, item.Ready h) ∧
    ∃ obj, Arrays.literal (some Family.array.proto) (p.values.map some) = some obj ∧
      let (i,next) := h.allocate obj
      h.node i = none ∧ next.node i = some obj ∧
        (∀ invoke, Get invoke next i iterKey (.object i)
          next.nodes.length (.normal (.object valuesId),next)) ∧
        w = Indexed.start next i .value

theorem created (ok : create h p = some w) : Created h p w := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨obj,lit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,path,rest⟩ := Assign.bind_some_iff.mp rest
  cases rest
  exact ⟨ready_all (GeneratorMeta.guarded read),
    obj,lit,h.allocate_fresh obj,h.node_allocate obj,
    Indexed.get_data (of_decide_eq_true (GeneratorMeta.guarded path)),rfl⟩

end JsProof.Test262.RegExpReceiver
