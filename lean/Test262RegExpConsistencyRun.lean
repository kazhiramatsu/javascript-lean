import Test262RegExpConsistencyExec
import Test262FunctionConsistencyRead

/-! The legacy static surface of RegExp is a parameter. Even if
the implementation performs additional compatible ordinary changes
as a result of exec, observation of a locked value is stable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpConsistency
open Objects Values
open FunctionConsistency (Read)
open LockedDescriptor (guardValue Reported reported rechecked)
open LockedValue (Changes Revised)
open DescriptorCopies (field Saved)
open DescriptorScripts (attributes)

inductive Action where
  | status (slot : Read) (expected : Bool)
  | across (matcher : Match) (a b : Read)
  deriving Repr, Lean.ToExpr

structure Program where
  key : Text
  action : Action
  deriving Repr, Lean.ToExpr

def status (d : Read) (expected : Bool) := !d.symbolic && !expected

def check (p : Program) : Bool :=
  match p.action with
  | .status slot expected => status slot expected
  | .across matcher a b =>
    (success matcher).isSome && FunctionConsistency.check ⟨p.key,.direct,a,b⟩

def Agrees (h : Heap Unit) (i : ObjectId) (k : Key) (t : Object) (left right : Read) : Prop :=
  ∃ a b v, Saved h i k a ∧ Saved (a.heap.setNode i t) i k b ∧ a.id ≠ b.id ∧
    b.heap.node a.id = some (attributes a.source) ∧ b.heap.node b.id = some (attributes b.source) ∧
    field (attributes a.source) left.slot = some v ∧ field (attributes b.source) right.slot = some v

def Passed (p : Program) (h : Heap Unit) (i : ObjectId) (b : Bool) (o : Object) : Prop :=
  match p.action with
  | .status slot expected =>
    b = true → ∃ d, Saved h i (.string p.key) d ∧
      field (attributes d.source) slot.slot = some (.primitive (.flag expected))
  | .across matcher first last =>
    Reported h i (.string p.key) o ∧
      (guardValue o (.string p.key) = true → Executed matcher ∧
        ∀ t, Changes o t → Agrees h i (.string p.key) t first last)

theorem holds {slot expected} (ok : status slot expected = true) (x : Objects.Value) (e : Bool) :
    field (attributes (.data x false e false)) slot.slot = some (.primitive (.flag expected)) := by
  cases slot <;> cases expected <;> first | rfl | cases ok

theorem passed {p o b h i t} (ok : check p = true) (change : Revised o (.string p.key) b t)
    (node : Heap.node (S := Unit) h i = some t) : Passed p h i b t := by
  unfold check at ok
  unfold Passed
  cases form : p.action with
  | status slot expected =>
    rw [form] at ok
    intro yes
    subst b
    obtain ⟨x,e,own⟩ := change.locked
    let d := Descriptor.data x false e false
    let desc := attributes d
    exact ⟨⟨d,(h.allocate desc).1,(h.allocate desc).2⟩,
      ⟨t,node,own,rfl,h.allocate_fresh desc,h.node_allocate desc,
        fun _ _ prior => Heap.allocate_preserves prior desc⟩,holds ok x e⟩
  | across matcher first last =>
    rw [form] at ok
    obtain ⟨run,compare⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨reported node _,fun guard => ⟨executed run,?_⟩⟩
    intro next steps
    obtain ⟨a,c,x,e,before,after,diff,old,current,one,two,_⟩ := rechecked node guard steps
    obtain ⟨v,same⟩ := FunctionConsistency.compare compare x e
    refine ⟨a,c,v,before,after,diff,old,current,?_⟩
    rw [one,two]
    exact same

def Verified (p : Program) : Prop :=
  ∀ (h : Heap Unit) (id : ObjectId) (o : Object), h.node id = some o →
    ∃ b t after, Revised o (.string p.key) b t ∧
      Objects.Properties.defineProperty .reflect LockedValue.hooks (LockedValue.world o)
        1 (.object 0) (.string p.key) (.object 1) = some (LockedValue.Result b t) ∧
      Objects.Properties.applyOne .reflect h id (.string p.key) LockedValue.request =
        some (.normal (.primitive (.flag b)),after) ∧
      after.node id = some t ∧ (∀ j, j ≠ id → after.node j = h.node j) ∧ Passed p after id b t

theorem verified {p} (ok : check p = true) : Verified p := by
  intro h id o node
  obtain ⟨b,t,action⟩ := LockedValue.total o (.string p.key)
  obtain ⟨after,ran,post,frame⟩ := action.at_target node
  exact ⟨b,t,after,action,action.run,ran,post,frame,passed ok action post⟩

end JsProof.Test262.RegExpConsistency
