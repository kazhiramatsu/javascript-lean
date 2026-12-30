import ObjectIntlLocaleSlotPatched

/-!
Separate the two live receiver identities. Copying a locale uses the slot,
updates the new record, and leaves both old getters and old toString intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Options (field)
open Locales (text)
open ConstructorRealm (instanceObject)

def accessor : Subclass.Memory :=
  let h := (Subclass.basis "collation" true).heap
  let h := Subclass.created h 2
  Subclass.created (h.allocate {}).2 2

def property (x : Slot) := (x.co.map text).getD .undef

def inspect (x y : Slot) : Calls Unit := fun id self argv h =>
  if id = 4 ∧ argv = [] ∧ initialized stamped Service.locale.name self = true then
    (.normal (property (if self = .object 6 then x else y)),h)
  else (.typeError,h)

def Exposes (x y : Slot) (id : ObjectId) (value : Value) :=
  Get (inspect x y) accessor id (field "collation") (.object id) 2 (.normal value,accessor)

theorem original (x y : Slot) : Exposes x y 6 (property x) :=
  ⟨some ⟨2,.accessor (some 4) none false true⟩,
    .parent (o:=instanceObject 2) rfl rfl rfl
      (.own (o:=Subclass.proto "collation" true) rfl (Object.own_put _ _ _)),.getter⟩

theorem replacement (x y : Slot) : Exposes x y 8 (property y) :=
  ⟨some ⟨2,.accessor (some 4) none false true⟩,
    .parent (o:=instanceObject 2) rfl rfl rfl
      (.own (o:=Subclass.proto "collation" true) rfl (Object.own_put _ _ _)),.getter⟩

structure Trial where
  raw : Text
  edit : Add
  before : Text
  after : Text
  collation : Option (Text × Text)
  deriving DecidableEq, Repr, Lean.ToExpr

def trial (q : Trial) : Option Bool := do
  let x ← construct q.raw .unchanged
  let y ← construct x.tag q.edit
  guard (x.tag = q.before ∧ y.tag = q.after)
  if let some (a,b) := q.collation then return decide (x.co = some a ∧ y.co = some b)
  return true

structure Copied (q : Trial) (x y : Slot) : Prop where
  first : Created q.raw .unchanged x
  base : Subclass.Uses .locale TagOrder.base 3 2 [text q.raw]
  bypass : DirectRead (store x.tag [] ) (.object 6) x.tag
  changed : Created x.tag q.edit y
  result : Direct (.object 6) q.edit y
  oldString : say q.edit 6 x.tag = some (.normal (text q.before), finalHeap q.edit)
  newString : say q.edit 8 y.tag = some (.normal (text q.after), finalHeap q.edit)
  collations : ∀ a b, q.collation = some (a,b) →
    Exposes x y 6 (text a) ∧ Exposes x y 8 (text b)

theorem copied {q} (ok : trial q = some true) : ∃ x y, Copied q x y := by
  obtain ⟨x,first,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,last,step⟩ := Assign.bind_some_iff.mp next
  obtain ⟨strings,tail⟩ := TagOrder.guarded step
  have result := direct (.object 6) q.edit y
  refine ⟨x,y,created first,(TagOrder.label q.raw x.tag).allocate,bypass rfl,created last,
    result,?_,?_,?_⟩
  · rw [← strings.1]; exact result.old _
  · rw [← strings.2]; exact result.said
  · intro a b both
    rw [both] at tail
    have co : x.co = some a ∧ y.co = some b := of_decide_eq_true (Option.some.inj tail)
    have old := original x y
    have current := replacement x y
    unfold property at old current
    rw [co.1] at old
    rw [co.2] at current
    exact ⟨old,current⟩

end JsProof.Objects.Intl.LocaleSlot
