import Test262LockedDescriptor

/-! The guard rejects accessor views, including ones with a throwing
getter. Both function shapes return the new own descriptor without
any writes to the target. Their results need no assumptions about the
initial presence, value or flags of caller or arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionConsistency
open Values Objects
open Objects.Properties (Field applyOne)
open LockedDescriptor (guardValue Reported reported rechecked)
open Objects.LockedValue (request Revised total)
open DescriptorCopies (Saved field)
open DescriptorScripts (attributes)

inductive Call where
  | direct | relay
  deriving Repr, Lean.ToExpr

inductive Returned (h : Heap Unit) (i : ObjectId) (k : Key) :
    Call → DescriptorCopies.Copy Unit → Prop where
  | direct : Saved h i k a → Returned h i k .direct a
  | relay : Returned h i k .direct a → Returned h i k .relay a

theorem returned {h i k a} (route : Call) (saved : Saved h i k a) :
    Returned h i k route a := by
  cases route with
  | direct => exact .direct saved
  | relay => exact .relay (.direct saved)

inductive Read where
  | value | configurable | writable
  deriving Repr, Lean.ToExpr

def Read.slot : Read → Field
  | .value => .value
  | .configurable => .configurable
  | .writable => .writable

def Read.symbolic : Read → Bool
  | .value => true
  | _ => false

structure Program where
  name : Text
  route : Call
  left : Read
  right : Read
  deriving Repr, Lean.ToExpr

def Program.key (p : Program) := Key.string p.name

def check (p : Program) := decide (p.left.symbolic = p.right.symbolic)

theorem compare {p : Program} (ok : check p = true) (x : Objects.Value) (e : Bool) :
    ∃ v, field (attributes (.data x false e false)) p.left.slot = some v ∧
      field (attributes (.data x false e false)) p.right.slot = some v := by
  cases p with
  | mk name route left right =>
    cases left <;> cases right <;> first | exact ⟨_,rfl,rfl⟩ | cases ok

theorem overwrite_same {h : Heap Unit} {i o} (hit : h.node i = some o) : h.setNode i o = h := by
  suffices ∀ ns j, (Heap.mk ns ()).node j = some o → ns.set j o = ns by
    cases h with
    | mk ns extra =>
      cases extra
      unfold Heap.setNode
      exact congrArg (fun data => Heap.mk data ()) (this ns i hit)
  intro ns
  induction ns with
  | nil => intro j; cases j <;> intro miss <;> cases miss
  | cons head tail ih =>
    intro j seen
    cases j with
    | zero => cases seen; rfl
    | succ j => exact congrArg (fun rest => head :: rest) (ih j seen)

def Passed (p : Program) (h : Heap Unit) (i : ObjectId) (o : Object) : Prop :=
  Reported h i p.key o ∧ (guardValue o p.key = true →
    ∃ a b v, Saved h i p.key a ∧ Returned a.heap i p.key p.route b ∧ a.id ≠ b.id ∧
      b.heap.node a.id = some (attributes a.source) ∧ b.heap.node b.id = some (attributes b.source) ∧
      field (attributes a.source) p.left.slot = some v ∧
      field (attributes b.source) p.right.slot = some v)

theorem passed {p h i o} (ok : check p = true) (node : Heap.node (S := Unit) h i = some o) :
    Passed p h i o := by
  refine ⟨reported node _,fun active => ?_⟩
  obtain ⟨a,b,x,e,first,second,diff,old,current,one,two,_⟩ := rechecked node active .same
  have keep : a.heap.node i = some o := by
    obtain ⟨_,_,_,_,_,_,frame⟩ := first
    exact frame _ _ node
  rw [overwrite_same keep] at second
  obtain ⟨v,compared⟩ := compare ok x e
  refine ⟨a,b,v,first,returned p.route second,diff,old,current,?_⟩
  rw [one,two]
  exact compared

def Verified (p : Program) : Prop :=
  ∀ (h : Heap Unit) (id : ObjectId) (o : Object), h.node id = some o →
    ∃ b t after, Revised o p.key b t ∧
      Objects.Properties.defineProperty .reflect LockedValue.hooks (LockedValue.world o)
        1 (.object 0) p.key (.object 1) = some (LockedValue.Result b t) ∧
      applyOne .reflect h id p.key request = some (.normal (.primitive (.flag b)),after) ∧
      after.node id = some t ∧ (∀ j, j ≠ id → after.node j = h.node j) ∧ Passed p after id t

theorem verified {p} (ok : check p = true) : Verified p := by
  intro h id o node
  obtain ⟨b,t,action⟩ := total o p.key
  obtain ⟨after,ran,post,frame⟩ := action.at_target node
  exact ⟨b,t,after,action,action.run,ran,post,frame,passed ok post⟩

end JsProof.Test262.FunctionConsistency
