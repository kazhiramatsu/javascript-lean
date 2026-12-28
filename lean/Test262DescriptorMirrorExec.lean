import Test262DescriptorMirrorImage
import ObjectLineage
import ObjectEnumerateMembership

/-! Object.getOwnPropertyDescriptors with ordinary objects and
primitive wrappers. The object-to-property conversion used for the
singular method stays in the existing descriptor Script semantics. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (Store V boolean checkValue ordinary)
abbrev Term := DescriptorScripts.Expr

def ordinaryObject (h : Store) (i : ObjectId) : Option Object := do
  guard (i != DescriptorScripts.root && ordinary h i)
  h.node i

def asObject (h : Store) : V → Option Object
  | .object i => ordinaryObject h i
  | primitive => Assign.wrapper (fun _ => some DescriptorScripts.root) primitive

def plural (h : Store) (term : Term) : Option (ObjectId × Store) := do
  let (v,t) ← checkValue h term
  guard (!t.extra.invalid)
  let o ← asObject t v
  copy t o

def Created (h : Store) (term : Term) (i : ObjectId) (out : Store) : Prop :=
  ∃ v t o, DescriptorScripts.eval h term = some (.normal v,t) ∧
    t.extra.invalid = false ∧ asObject t v = some o ∧ Assembled t o i out

theorem plural_iff {h term i out} : plural h term = some (i,out) ↔ Created h term i out := by
  unfold plural
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨valid,finish⟩ := DescriptorScripts.guard_then.mp more
    obtain ⟨o,wrapped,made⟩ := Assign.bind_some_iff.mp finish
    rw [Bool.not_eq_true'] at valid
    exact ⟨_,_,_,DescriptorScripts.checkValue_iff.mp ran,valid,wrapped,copy_iff.mp made⟩
  · rintro ⟨v,t,o,ran,valid,wrapped,made⟩
    apply Assign.bind_some_iff.mpr
    refine ⟨_,DescriptorScripts.checkValue_iff.mpr ran,?_⟩
    exact DescriptorScripts.guard_then.mpr
      ⟨by rw [Bool.not_eq_true']; exact valid,Assign.bind_some_iff.mpr ⟨_,wrapped,copy_iff.mpr made⟩⟩

def nullish : V → Bool
  | .primitive .null | .primitive .undef => true
  | _ => false

def fails (h : Store) (term : Term) : Option Store := do
  let (v,t) ← checkValue h term
  guard (!t.extra.invalid && nullish v)
  return t

theorem failed {h term t} (ok : fails h term = some t) :
    ∃ v, DescriptorScripts.eval h term = some (.normal v,t) ∧
      (v = .primitive .null ∨ v = .undef) ∧ asObject t v = none := by
  unfold fails at ok
  obtain ⟨⟨v,u⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp more
  cases eq
  refine ⟨v,DescriptorScripts.checkValue_iff.mp ran,?_⟩
  have input := (Bool.and_eq_true_iff.mp yes).2
  cases v with
  | symbol | object => cases input
  | primitive d =>
    cases d <;> cases input
    all_goals first | exact ⟨.inl rfl,rfl⟩ | exact ⟨.inr rfl,rfl⟩

inductive Subject where
  | variableName (name : String)
  | all (term : Term)
  deriving Lean.ToExpr, Repr

def resolve (h : Store) : Subject → Option (ObjectId × Store)
  | .all e => plural h e
  | .variableName x => do
    let .object i ← DescriptorScripts.lookup h x | none
    let _ ← ordinaryObject h i
    return (i,h)

theorem subjects {h s i t} (ok : resolve h s = some (i,t)) :
    (∃ e, s = .all e ∧ Created h e i t) ∨
    (∃ x, s = .variableName x ∧ DescriptorScripts.lookup h x = some (.object i) ∧ t = h) := by
  cases s with
  | all e => exact .inl ⟨_,rfl,plural_iff.mp ok⟩
  | variableName x =>
    rw [resolve] at ok
    obtain ⟨v,seen,more⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | symbol | primitive => cases more
    | object j =>
      obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact .inr ⟨_,rfl,seen,rfl⟩

end JsProof.Test262.DescriptorMirror
