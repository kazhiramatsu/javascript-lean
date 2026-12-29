import ObjectBufferTransfer

/-!
A borrowed getter receives its actual this and zero arguments. Exceptional observations
include a complete descriptor write when requested, even for the variant in which
Object.defineProperties is inside the throwing thunk. Both branches require that write to succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlots
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


inductive Install where
  | absent | inside | outside
  deriving Lean.ToExpr, DecidableEq, Repr

/-- For views the backing buffers are not passed to the getter.
The four receivers are the plain object, Array, Int8Array and DataView.
Only the foreign-buffer case gives a receiver actual buffer slots. -/
inductive Family where
  | bare
  | primitives
  | objects (typedShared dataShared : Bool)
  | buffer (shared : Bool) (copy : Install)
  deriving Lean.ToExpr, DecidableEq, Repr

def Family.slots : Family → Option Slots
  | .buffer s _ => if s then some (.shared 4 none) else some (.array 4 none)
  | _ => none

def Family.copies : Family → Bool
  | .buffer _ .inside | .buffer _ .outside => true
  | _ => false

def Family.args : Family → List Objects.Value
  | .bare => [.undef]
  | .primitives => [.undef,.primitive .null,sizeValue 42,.primitive (.text [49]),
                   flagValue true,flagValue false,.symbol 0]
  | .objects .. => [.object 4,.object 6,.object 7,.object 8]
  | .buffer .. => [.object 4]

def Family.prepare (q : Family) (h : Heap (Option Slots)) : Heap (Option Slots) :=
  match q with
  | .objects .. => {h with nodes := h.nodes ++ [{},{},{}]}
  | _ => h

theorem backing_not_receiver (a b : Bool) :
    (Slots.create a 8 none).isSome ∧ (Slots.create b 8 none).isSome ∧
    (∀ h : Heap (Option Slots), h.extra = none →
      let v := Family.prepare (.objects a b) h
      receiver v (.object 7) = none ∧ receiver v (.object 8) = none) :=
  ⟨by cases a <;> rfl, by cases b <;> rfl,fun _ _ => ⟨rfl,rfl⟩⟩

def denied (k : Accessor) (h : Heap (Option Slots)) (x : Objects.Value) :=
  match dispatch k 1 x [] h with
  | (.typeError,_) => true
  | _ => false

theorem denied_iff {k h x} :
    denied k h x = true ↔
      dispatch k 1 x [] h = (.typeError,h) ∧ matchesBrand k (receiver h x) = false := by
  rw [denied,dispatch,← rejected]
  cases inspect k (receiver h x) <;> simp

def rejectCopy (k : Accessor) (h : Heap (Option Slots)) :=
  match transplant k h with
  | some (.normal (.object 4),t) =>
    match Buffers.lookup k t 4 with
    | some (.typeError,_) => true
    | _ => false
  | _ => false

theorem rejectCopy_iff {k b} :
    rejectCopy k (described k b) = true ↔ matchesBrand k b = false := by
  rw [← rejected,rejectCopy,copied]
  change (match Buffers.lookup k (installed k b) 4 with
    | some (.typeError,_) => true
    | _ => false) = true ↔ _
  rw [(after_copy k b).2.2]
  cases inspect k b <;> simp

def calls (k : Accessor) (q : Family) (testType : Bool) : Bool :=
  match extract k q.slots with
  | some (.normal (.object 1),h) =>
    (!testType || (hooks k).callable h 1) &&
    q.args.all (denied k (q.prepare h)) &&
    (!q.copies || rejectCopy k h)
  | _ => false

def Denials (k : Accessor) (q : Family) (testType : Bool) : Prop :=
  let h := described k q.slots
  (testType = true → (hooks k).callable h 1 = true) ∧
  (∀ x ∈ q.args, dispatch k 1 x [] (q.prepare h) = (.typeError,q.prepare h) ∧
    matchesBrand k (receiver (q.prepare h) x) = false) ∧
  (q.copies = true → matchesBrand k q.slots = false)

theorem whenever (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x
  · exact ⟨fun _ h => (by cases h),fun _ => rfl⟩
  · exact ⟨fun h _ => h,fun h => h rfl⟩

theorem calls_iff {k q ty} : calls k q ty = true ↔ Denials k q ty := by
  rw [calls,(extracted k q.slots).2.2]
  change (((!ty || (hooks k).callable (described k q.slots) 1) &&
    q.args.all (denied k (q.prepare (described k q.slots)))) &&
    (!q.copies || rejectCopy k (described k q.slots))) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,whenever,whenever,checked_all]
  constructor
  · rintro ⟨⟨isCall,each⟩,copy⟩
    exact ⟨isCall,fun x mem => denied_iff.mp (each x mem),
      fun yes => rejectCopy_iff.mp (copy yes)⟩
  · rintro ⟨isCall,each,copy⟩
    exact ⟨⟨isCall,fun x mem => denied_iff.mpr (each x mem)⟩,
      fun yes => rejectCopy_iff.mpr (copy yes)⟩

theorem Denials.preserved {k q ty} (ok : Denials k q ty) (writes : q.copies = true) :
    transplant k (described k q.slots) = some (.normal (.object 4),installed k q.slots) ∧
    Buffers.lookup k (installed k q.slots) 4 = some (.typeError,installed k q.slots) ∧
    (installed k q.slots).extra = q.slots :=
  copy_fails_at_get (ok.2.2 writes)

def onPrototype (k : Accessor) :=
  match Buffers.lookup k (realm k none false) 2 with
  | some (.typeError,_) => true
  | _ => false

theorem onPrototype_iff {k} :
    onPrototype k = true ↔
    Get (dispatch k) (realm k none false) 2 k.key (.object 2) 2
      (.typeError,realm k none false) := by
  rw [onPrototype,prototype]
  exact ⟨fun _ => get_iff.mpr (prototype k none false),fun _ => rfl⟩

end JsProof.Test262.BufferSlots
