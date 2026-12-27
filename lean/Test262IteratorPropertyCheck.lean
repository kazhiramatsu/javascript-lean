import Test262IteratorFields

/-! verifyProperty over the heap obtained by actual iterator creation.
Optional SameValue checks precede the active write and delete trials. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProperty
open Objects
open IteratorObjects
open Values (Text Datum)
open StringScripts (getter)
open JsProof.Test262.Properties (Probed)

inductive Test where
  | tag (text : Text)
  | typeName (text : Text)
  deriving Lean.ToExpr

structure Program where
  subject : IteratorObjects.Source
  before : Option Test
  field : Field
  expected : Option Datum
  write : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def pre (k : IteratorObjects.Kind) : Option Test → Bool
  | none => true
  | some (.tag t) => decide (t = Assignments.ascii k.tag)
  | some (.typeName t) => decide (t = Assignments.ascii "function")

inductive Observed (x : IteratorObjects.Source) : Option Test → Prop where
  | skip : Observed x none
  | tag : KeyRead x → Get getter x.heap x.kind.owner tagKey (.object x.kind.owner) 1
      (.normal (.primitive (.text t)),x.heap) → Observed x (some (.tag t))
  | typeName : Get getter x.heap x.kind.owner nextKey (.object x.kind.owner) 1
      (.normal v,x.heap) →
      IntrinsicType.typeOf (callable x.kind) v = .primitive (.text t) →
      Observed x (some (.typeName t))

theorem observed {x : IteratorObjects.Source} (started : Started x) (ok : pre x.kind test = true) :
    Observed x test := by
  cases test with
  | none => exact .skip
  | some item =>
    cases item with
    | tag t =>
      rw [pre,decide_eq_true_eq] at ok
      subst t
      exact .tag (tag_resolved x) (tag_read started)
    | typeName t =>
      rw [pre,decide_eq_true_eq] at ok
      subst t
      exact .typeName started.owner_read (next_callable _)

def expect (k : IteratorObjects.Kind) (f : Field) : Option Datum → Bool
  | none => true
  | some d => JsProof.Test262.Properties.same (.primitive d) (value k f)

def check (p : Program) :=
  Strings.allowed p.subject.input && pre p.subject.kind p.before &&
    expect p.subject.kind p.field p.expected &&
    decide (p.write = writable p.field ∧ p.enumerable = false ∧ p.configurable = true)

structure Verified (p : Program) : Prop where
  created : Started p.subject
  symbol : KeyRead p.subject
  method : Get getter p.subject.heap p.subject.kind.owner nextKey
    (.object p.subject.kind.owner) 1 (.normal (.object p.subject.kind.nextId),p.subject.heap)
  before : Observed p.subject p.before
  binding : ∀ d, p.expected = some d → Objects.Value.primitive d = value p.subject.kind p.field
  attributes : p.write = writable p.field ∧ p.enumerable = false ∧ p.configurable = true
  helper : ∃ u, Probed getter p.subject.heap (target p.subject.kind p.field)
    (label p.field) (value p.subject.kind p.field) (trial p.field) p.write u

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨allowed,first⟩,valueOk⟩,attrs⟩ := ok
  have made := started (x := p.subject) allowed
  refine ⟨made,tag_resolved _,made.owner_read,observed made first,?_,attrs,?_⟩
  · intro d eq
    rw [eq,expect] at valueOk
    exact (JsProof.Test262.Properties.same_iff _ _).mp valueOk
  · rw [attrs.1]
    exact probe made p.field

end JsProof.Test262.IteratorProperty
