import Test262IteratorStart
import Test262IntrinsicTypeRules

/-! Metadata and helper write trials for the two iterator prototypes.
These declarations are derived from the installed methods and tags.
Neither assertion literals nor expected attributes supply the values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.IteratorProperty
open Objects
open IteratorObjects
open StringScripts (getter)
open PrimitiveHome (key)
open JsProof.Test262.Properties (Site Probed)
open Values (Text)

inductive Field where
  | name | length | method | tag
  deriving Repr, Lean.ToExpr

def label : Field → Key
  | .name => key "name"
  | .length => Assign.lengthKey
  | .method => nextKey
  | .tag => tagKey

def target (k : IteratorObjects.Kind) : Field → ObjectId
  | .name | .length => k.nextId
  | .method | .tag => k.owner

def value (k : IteratorObjects.Kind) : Field → Objects.Value
  | .name => .primitive (.text (Assignments.ascii "next"))
  | .length => .primitive (.number .posZero)
  | .method => .object k.nextId
  | .tag => .primitive (.text (Assignments.ascii k.tag))

def writable : Field → Bool
  | .method => true
  | _ => false

def trial : Field → Objects.Value
  | .length => .primitive (.number (.ofNat 1))
  | _ => .primitive (.text (Assignments.ascii "unlikelyValue"))

set_option exponentiation.threshold 2048 in
theorem alternative (k : IteratorObjects.Kind) (f : Field) : value k f ≠ trial f := by
  cases k <;> cases f <;> decide

theorem present {x : IteratorObjects.Source} (ok : Started x) (f : Field) :
    ∃ o, x.heap.node (target x.kind f) = some o ∧
      o.own (label f) = some (.data (value x.kind f) (writable f) false true) := by
  cases f with
  | name | length => exact ⟨_,ok.method,rfl⟩
  | method | tag => exact ⟨_,ok.holder,rfl⟩

theorem probe {x : IteratorObjects.Source} (ok : Started x) (f : Field) :
    ∃ after, Probed getter x.heap (target x.kind f) (label f)
      (value x.kind f) (trial f) (writable f) after := by
  obtain ⟨_,node,own⟩ := present ok f
  exact JsProof.Test262.Properties.probed getter node own (alternative x.kind f)

def KeyRead (x : IteratorObjects.Source) :=
  Get getter x.heap x.kind.globalId (key "Symbol") (.object x.kind.globalId) 3
    (.normal (.object x.kind.symbolId),x.heap) ∧
  Get getter x.heap x.kind.symbolId (key "toStringTag") (.object x.kind.symbolId) 3
    (.normal (.symbol Symbols.Constant.toStringTag.id),x.heap)

theorem tag_resolved (x : IteratorObjects.Source) : KeyRead x := by
  cases x <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem tag_read {x : IteratorObjects.Source} (ok : Started x) :
    Get getter x.heap x.kind.owner tagKey (.object x.kind.owner) 1
      (.normal (value x.kind .tag),x.heap) :=
  ⟨_,.own ok.holder (d := .data (value x.kind .tag) false false true) rfl,.data⟩

def callable (k : IteratorObjects.Kind) (n : ObjectId) := decide (n = k.nextId)

theorem next_callable (k : IteratorObjects.Kind) :
    IntrinsicType.typeOf (callable k) (value k .method) =
      .primitive (.text (Assignments.ascii "function")) := by
  cases k <;> rfl

end JsProof.Test262.IteratorProperty
