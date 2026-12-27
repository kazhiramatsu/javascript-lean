import ObjectDefineOwn
import ObjectToDescriptor

/-! Object.defineProperty and Reflect.defineProperty on ordinary
objects, starting with an evaluated property key. Both must perform
ToPropertyDescriptor before retrieving the target's current descriptor.
A conversion exception is different from a failed internal definition. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Properties

inductive Method where
  | object | reflect
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.result (i : ObjectId) (accepted : Bool) : Method → Completion Value
  | .reflect => .normal (.primitive (.flag accepted))
  | .object => if accepted then .normal (.object i) else .typeError

variable {S : Type}

def applyOne (m : Method) (h : Heap S) (i : ObjectId) (k : Key) (d : Fields) :
    Option (Outcome S Value) :=
  match h.node i with
  | none => none
  | some o =>
    match define o k d with
    | none => some (m.result i false,h)
    | some updated => some (m.result i true,h.setNode i updated)

inductive Applies (m : Method) (h : Heap S) (i : ObjectId) (k : Key) (d : Fields) :
    Outcome S Value → Prop where
  | reject : h.node i = some o → (¬ ∃ updated, Applied o k d updated) →
      Applies m h i k d (m.result i false,h)
  | write : h.node i = some o → Applied o k d updated →
      Applies m h i k d (m.result i true,h.setNode i updated)

def defineProperty (m : Method) (hooks : Hooks S) (h : Heap S) (fuel : Nat)
    (target : Value) (k : Key) (attributes : Value) : Option (Outcome S Value) :=
  match target with
  | .object i => do
    let r ← toDescriptor hooks h fuel attributes
    r.bind fun d t => applyOne m t i k d
  | _ => some (.typeError,h)

variable {m : Method} {hooks : Hooks S} {h t : Heap S} {i fuel : Nat} {k : Key}
  {d : Fields} {o : Object} {v target : Value} {out : Outcome S Value}

theorem applyOne_iff : applyOne m h i k d = some out ↔ Applies m h i k d out := by
  constructor
  · unfold applyOne
    cases node : h.node i with
    | none => intro e; cases e
    | some obj =>
      simp only
      cases change : define obj k d with
      | none => intro e; cases e; exact .reject node (rejected_iff.mp change)
      | some updated => intro e; cases e; exact .write node (define_iff.mp change)
  · intro a
    cases a with
    | reject node denied =>
      simp only [applyOne,node,rejected_iff.mpr denied]
    | write node written =>
      simp only [applyOne,node,define_iff.mpr written]

theorem Applies.frame {r : Completion Value} (a : Applies m h i k d (r,t)) :
    t.extra = h.extra ∧ ∀ j, j ≠ i → t.node j = h.node j := by
  cases a with
  | reject => exact ⟨rfl,fun _ _ => rfl⟩
  | write => exact ⟨rfl,fun _ ne => h.node_setNode_other ne _⟩

theorem Applies.success (a : Applies m h i k d (m.result i true,t)) :
    ∃ before after, h.node i = some before ∧ Applied before k d after ∧
      t.node i = some after ∧ t = h.setNode i after := by
  have distinct : m.result i false ≠ m.result i true := by
    cases m <;> intro bad <;> cases bad
  generalize val : m.result i true = r at a
  cases a with
  | reject _ _ => exact False.elim (distinct val.symm)
  | write node written => exact ⟨_,_,node,written,Heap.node_setNode node _,rfl⟩

theorem reflect_rejection (a : Applies .reflect h i k d (.normal (.primitive (.flag false)),t)) :
    t = h ∧ Applies .object h i k d (.typeError,h) := by
  cases a with
  | reject node denied => exact ⟨rfl,.reject node denied⟩

theorem after_conversion (ok : toDescriptor hooks h fuel v = some (.normal d,t)) :
    defineProperty m hooks h fuel (.object i) k v = applyOne m t i k d := by
  unfold defineProperty
  rw [ok]
  rfl

theorem conversion_error (bad : toDescriptor hooks h fuel v = some (.typeError,t)) :
    defineProperty m hooks h fuel (.object i) k v = some (.typeError,t) := by
  unfold defineProperty
  rw [bad]
  rfl

theorem conversion_throw {x : Value}
    (bad : toDescriptor hooks h fuel v = some (.throwValue x,t)) :
    defineProperty m hooks h fuel (.object i) k v = some (.throwValue x,t) := by
  unfold defineProperty
  rw [bad]
  rfl

theorem successful_definition {final : Heap S}
    (ok : defineProperty .object hooks h fuel (.object i) k v = some (.normal (.object i),final)) :
    ∃ d t before after, toDescriptor hooks h fuel v = some (.normal d,t) ∧
      d.valid = true ∧ t.node i = some before ∧ Applied before k d after ∧
      final.node i = some after ∧ final = t.setNode i after := by
  unfold defineProperty at ok
  cases r : toDescriptor hooks h fuel v with
  | none => rw [r] at ok; cases ok
  | some result =>
    obtain ⟨completion,t⟩ := result
    rw [r] at ok
    cases completion with
    | typeError | throwValue => cases ok
    | normal d =>
      change applyOne .object t i k d = some (.normal (.object i),final) at ok
      obtain ⟨before,after,node,changed,atTarget,updated⟩ :=
        Applies.success (m := .object) (applyOne_iff.mp ok)
      exact ⟨d,t,before,after,rfl,toDescriptor_valid r,node,changed,atTarget,updated⟩

end JsProof.Objects.Properties
