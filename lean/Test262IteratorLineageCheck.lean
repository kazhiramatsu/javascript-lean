import Test262ArrayIteratorStart

/-! Both prototype walks take place in one realm. Their concrete
prototypes have different identities and their parents have the same
identity. Equality can only be certified at the shared parent. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLineage
open Objects
open ArrayIterator (Context)
open IteratorObjects (Source)

structure Program where
  first : Source
  arrayParent : Bool
  firstParent : Bool
  deriving Lean.ToExpr

def left (x : Source) (up : Bool) := if up then x.kind.base else x.kind.owner
def right (x : Source) (up : Bool) :=
  if up then x.kind.base else (Context.following x).owner

theorem common {x : Source} :
    left x a = right x b ↔ a = true ∧ b = true := by
  have s : left (.string []) a = right (.string []) b ↔ a = true ∧ b = true :=
    by cases a <;> cases b <;> decide
  have r : left (.regexp []) a = right (.regexp []) b ↔ a = true ∧ b = true :=
    by cases a <;> cases b <;> decide
  cases x with
  | string => exact s
  | boxed => cases a <;> cases b <;> decide
  | regexp => exact r

def check (p : Program) := Strings.allowed p.first.input &&
  decide (left p.first p.firstParent = right p.first p.arrayParent)

structure Verified (p : Program) : Prop where
  input : IteratorObjects.Started p.first
  created : ArrayIterator.Created (.following p.first)
  kept : ArrayIterator.Preserves p.first
  parents : p.arrayParent = true ∧ p.firstParent = true
  array :
    let c := Context.following p.first
    Lineage.objectGet StringCreation.boxes c.heap (.object c.iterator.1) =
      some (.normal (.object c.owner),c.heap) ∧
    Lineage.objectGet StringCreation.boxes c.heap (.object c.owner) =
      some (.normal (.object (right p.first p.arrayParent)),c.heap)
  original :
    let h := (Context.following p.first).heap
    Lineage.objectGet StringCreation.boxes h (.object p.first.kind.owner) =
      some (.normal (.object (left p.first p.firstParent)),h)
  same : left p.first p.firstParent = right p.first p.arrayParent

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have first := IteratorObjects.started (x := p.first) ok.1
  have second := ArrayIterator.created (.following p.first)
  obtain ⟨a,b⟩ := common.mp ok.2
  refine ⟨first,second,ArrayIterator.preserved _,⟨b,a⟩,?_,?_,ok.2⟩
  · rw [b];exact second.parents
  · rw [a];exact ArrayIterator.parent first

end JsProof.Test262.IteratorLineage
