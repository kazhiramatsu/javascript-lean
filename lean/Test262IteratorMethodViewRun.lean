import Test262IteratorSurface

/-! Descriptor inspection supplemented with an identity check between
a direct method read and the value read from the descriptor object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodView
open Objects
open IteratorSurface (Target Claim Resolved intrinsic inert descriptor Observed)
open IteratorShape (Entry)
open BoundInvocation (key)
open GeneratorMeta (guarded)

structure Program where
  target : Target
  property : Values.Text
  direct : Entry
  remaining : List Claim
  deriving Repr, Lean.ToExpr

def inspect (p : Program) : Option Bool := do
  let holder ← intrinsic.node p.target.id
  let d ← holder.own (.string p.property)
  let (i,t) := intrinsic.allocate (descriptor d)
  let left ← IteratorSurface.lookup t p.direct.path (key p.direct.name)
  let right ← IteratorSurface.lookup t i (key "value")
  guard (decide (left = .object p.direct.id))
  guard (Properties.same left right)
  return p.remaining.all (IteratorSurface.probe t i)

def check (p : Program) := decide (inspect p = some true)

def Verified (p : Program) :=
  Resolved p.target ∧ Resolved (.member p.direct) ∧
  IteratorSurface.callable p.direct.id = true ∧
  ∃ holder d i h,
    intrinsic.node p.target.id = some holder ∧ holder.own (.string p.property) = some d ∧
    intrinsic.allocate (descriptor d) = (i,h) ∧ intrinsic.node i = none ∧
    h.node i = some (descriptor d) ∧
    Get inert h p.direct.path (key p.direct.name) (.object p.direct.path) 1
      (.normal (.object p.direct.id),h) ∧
    Get inert h i (key "value") (.object i) 1 (.normal (.object p.direct.id),h) ∧
    ∀ c ∈ p.remaining, Observed h i c

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have pass : inspect p = some true := of_decide_eq_true ok
  unfold inspect at pass
  obtain ⟨holder,node,rest⟩ := Assign.bind_some_iff.mp pass
  obtain ⟨desc,own,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨left,direct,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨right,view,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
  rw [← (Properties.same_iff _ _).mp (guarded test)] at view
  rw [of_decide_eq_true (guarded method)] at direct view
  exact ⟨IteratorSurface.resolved _,IteratorSurface.resolved _,IteratorSurface.callable_entries _,
    holder,desc,_,_,node,own,rfl,intrinsic.allocate_fresh (descriptor desc),
    intrinsic.node_allocate (descriptor desc),IteratorSurface.looked direct,
    IteratorSurface.looked view,IteratorSurface.observations (Option.some.inj done)⟩

end JsProof.Test262.IteratorMethodView
