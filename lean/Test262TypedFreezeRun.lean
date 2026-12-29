import ObjectTypedIntegrity
import Test262TypedViewPlan

/-! Every observation concerns a view of the same resizable buffer.
A successful resize carries the complete byte image into the next
attempt. Freeze fails before reading a descriptor or closing a view. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.TypedFreeze
open Objects Values TypedViewPlan
open TypedArrays (Element)
open IteratorResize (Buffer Image)
open Resizable (Block)

inductive Op where
  | change (size : Nat)
  | freeze (slot : Slot) (typeError : Bool)
  deriving Repr, Lean.ToExpr

structure Case where
  layout : Layout
  actions : List Op
  deriving Repr, Lean.ToExpr

abbrev Program := List Case

def possible (layout : Layout) : Op → Bool
  | .change n => decide (n ≤ 8)
  | .freeze x expected => (locate layout x).isSome && expected

def checked (p : Case) := valid p.layout && p.actions.all (possible p.layout)

def check (p : Program) : Bool := p.all checked

def heap : Heap Unit := ⟨[{},{},{},{}],()⟩

inductive Steps (layout : Layout) (e : Element) (le : Bool) :
    Buffer → Block → List Op → Prop where
  | nil : Image e le s b → Steps layout e le s b []
  | move : Image e le s b → TypedGetter.Exact (n*e.bytes) →
      Resizable.Resize 0 b (n*e.bytes) true (true,c) →
      Steps layout e le (s.after n) c rest →
      Steps layout e le s b (.change n :: rest)
  | refuse {x r} :
      locate layout x = some r →
      (witness x r e b).length = r.length s.size →
      Integrity.apply (TypedArrays.IntegrityPrefix.methods (witness x r e b))
        heap (.object x.index) (.set .frozen) = some (.typeError,heap) →
      Steps layout e le s b rest →
      Steps layout e le s b (.freeze x true :: rest)

theorem steps {e le layout s b xs} (image : Image e le s b)
    (ok : xs.all (possible layout) = true) : Steps layout e le s b xs := by
  induction xs generalizing s b with
  | nil => exact .nil image
  | cons op rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    cases op with
    | change n =>
      have room : n ≤ 8 := of_decide_eq_true first
      obtain ⟨next,moved,after⟩ := image.change room
      exact .move image (resize_width room _) moved (ih after last)
    | freeze x wanted =>
      obtain ⟨present,rfl⟩ := Bool.and_eq_true_iff.mp first
      cases found : locate layout x with
      | none => rw [found] at present; cases present
      | some r =>
        exact .refuse found (IteratorResize.measured (r:=r) image)
          (TypedArrays.IntegrityPrefix.frozen heap (witness x r e b)) (ih image last)

def Verified (p : Program) : Prop :=
  ∀ c ∈ p, ∀ (e : Element) (le : Bool), Opened c.layout e le ∧
    Steps c.layout e le zero (first e) c.actions

theorem verified {p} (ok : check p = true) : Verified p := by
  intro c member e le
  obtain ⟨validLayout,rest⟩ := Bool.and_eq_true_iff.mp ((checked_all _ _).mp ok c member)
  have init := opened validLayout e le
  exact ⟨init,steps init.blank rest⟩

end JsProof.Test262.TypedFreeze
