import ObjectIntlMathRange
import ObjectIntlRelativeArray

/-!
Expose the result type for every admissible locale partition, including approximate or collapsed ranges. Retain the parts objects with their type and value fields. Source labels, not read by typeof, are projected away. Tags for plural categories have the six allowed values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.MathRange
open Values (Text)
open Relative (Part Memory build refs Built)
open Options (ascii)

inductive Category where
  | zero | one | two | few | many | other
  deriving Repr, Lean.ToExpr, DecidableEq

def Category.name : Category → String
  | .zero => "zero"
  | .one => "one"
  | .two => "two"
  | .few => "few"
  | .many => "many"
  | .other => "other"

abbrev Pieces := List (Text × Text)

def record (piece : Text × Text) : Part := ⟨piece.1,piece.2,none⟩
def render (xs : Pieces) := xs.flatMap Prod.snd

structure Data where
  range : Pair → Pieces
  category : Pair → Category
  length : ∀ p, (range p).length ≤ Arrays.maxLength
  size : ∀ p, (render (range p)).length ≤ 9007199254740991

def expected : Method → String
  | .parts => "object"
  | .text | .plural => "string"

def display (d : Data) (m : Method) (p : Pair) (h : Memory) : Outcome Unit Value :=
  match m with
  | .parts => (.normal (.object h.nodes.length),build h ((d.range p).map record))
  | .text => (.normal (.primitive (.text (render (d.range p)))),h)
  | .plural => (.normal (.primitive (.text (ascii (d.category p).name))),h)

def continuation (d : Data) (m : Method) : Next Unit Value := fun p h => some (display d m p h)

inductive Typed (h : Memory) : Outcome Unit Value → String → Prop where
  | text (v : Text) (small : v.length ≤ 9007199254740991) :
      Typed h (.normal (.primitive (.text v)),h) "string"
  | object (a : ObjectId) (vs : List Value) (ps : List Part) (t : Memory)
      (fresh : h.node a = none) (rows : Built t a vs ps)
      (room : vs.length ≤ Arrays.maxLength) (frame : Relative.preserves h t) :
      Typed h (.normal (.object a),t) "object"

theorem built (d : Data) (m : Method) (p : Pair) (h : Memory) :
    Typed h (display d m p h) (expected m) := by
  cases m with
  | text => exact .text _ (d.size _)
  | plural =>
    apply Typed.text
    cases d.category p <;> decide
  | parts =>
    have shape := Relative.built h ((d.range p).map record)
    refine .object _ _ _ _ ?_ shape ?_ (Relative.build_preserves h _)
    · exact (h.allocate_fresh {})
    · rw [shape.length,List.length_map]
      exact d.length _

theorem Accepted.displayed {slots ops h i x y a b t} {m : Method}
    (ok : Accepted m slots ops h i x y a b t) (p : ObjectId) (d : Data) :
    run m slots ops p h (.object i) x y (continuation d m) = some (display d m ⟨a,b⟩ t) ∧
    Typed t (display d m ⟨a,b⟩ t) (expected m) :=
  ⟨ok _ _ _,built ..⟩

end JsProof.Objects.Intl.MathRange
