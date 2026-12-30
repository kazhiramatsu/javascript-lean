import Test262SpeciesIdentityBody

/-! A whole file is either direct descriptor reads, a declaration
followed by invocations, or an empty derived class and an identity test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.SpeciesIdentity
open Objects
open Values (Text)
open SpeciesMeta (Family Site World initial root base fnProto sees seen refers Knows known knows)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open TopLevel (Env)

inductive Program where
  | direct (rows : List Row)
  | helper (declaration : Names) (rows : List Row)
  | extend (derived : String) (base : Family) (compareBase : Bool)
  deriving Lean.ToExpr

def check : Program → Bool
  | .direct rs => !rs.isEmpty && (inspectAll none initial rs).isSome
  | .helper d rs => !rs.isEmpty &&
    ((install d).bind fun t => inspectAll (some d) t rs).isSome
  | .extend _ f compareBase => childId == (if compareBase then f.id else childId)

structure Inherited (name : String) (f : Family) (compareBase : Bool) : Prop where
  binding : Lexical name
  lookedUp : Reads initial root (key f.name) (.object f.id)
  selected : ClassDefinition.Selected (heritage f) initial (.object f.id)
    (.normal ⟨f.id,some f.proto⟩,initial)
  prototype : (derived f name).node parentId = some (parentNode f)
  constructor : (derived f name).node childId = some (childNode f name)
  symbol : Knows (derived f name)
  getter : Get (call f) (derived f name) childId speciesKey (.object childId) 2
    (.normal (.object childId),derived f name)
  distinct : childId ≠ f.id
  equality : childId = if compareBase then f.id else childId

def Verified : Program → Prop
  | .direct rs => rs ≠ [] ∧ ∃ h, Checked none initial rs h
  | .helper d rs => rs ≠ [] ∧ ∃ t h, Installed d t ∧ Checked (some d) t rs h
  | .extend name f parent => Inherited name f parent

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | direct rs =>
    obtain ⟨ne,valid⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨(by intro nil;rw [nil] at ne;cases ne),?_⟩
    cases result : inspectAll none initial rs with
    | none => rw [result] at valid;cases valid
    | some h => exact ⟨h,checked result⟩
  | helper d rs =>
    obtain ⟨ne,valid⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨(by intro nil;rw [nil] at ne;cases ne),?_⟩
    cases ready : install d with
    | none => rw [ready] at valid;cases valid
    | some t =>
      rw [ready] at valid
      change (inspectAll (some d) t rs).isSome = true at valid
      cases result : inspectAll (some d) t rs with
      | none => rw [result] at valid;cases valid
      | some h => exact ⟨t,h,installed ready,checked result⟩
  | extend name f parent =>
    obtain ⟨read,_,baseClass⟩ := selected f
    obtain ⟨_,_,proto,node,_,_,ne⟩ := shape f name
    obtain ⟨symbol,invoked⟩ := returns_self f name
    exact ⟨lexical name,read,baseClass,proto,node,symbol,invoked,ne,Nat.eq_of_beq_eq_true ok⟩

end JsProof.Test262.SpeciesIdentity
