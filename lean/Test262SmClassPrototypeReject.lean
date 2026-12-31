import Test262SmClassPrototypeRead
import Test262SmClassMembersNames

/-!
A fresh class and its computed public method are allocated for each eval. Class declarations and named class expressions agree here because they fail before binding an exposed constructor. The separate fresh exception projection retains every caught error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)


open TargetSuper (fresh origin constructor)
open SmIntrinsicError (Ready Checked)

def Change.kind : Change → ClassStatic.Kind
  | .method => .method
  | .getter => .getter
  | .setter => .setter

def Trial.member (a : Trial) : SmClassMembers.Entry := ⟨true,a.what.kind,"prototype",.empty⟩

def Trial.before (a : Trial) (h : Store) :=
  a.member.allocate (fresh origin "a" 0 h)

def Trial.attempt (a : Trial) (h : Store) :=
  let (f,t) := a.before h
  Properties.applyOne .object t (h.nodes.length+1) (key "prototype") (a.what.kind.request f)

theorem Trial.absent (a : Trial) (h : Store) :
    let (f,t) := a.before h
    h.node (h.nodes.length+1) = none ∧
    t.node (h.nodes.length+1) = some (constructor "a" 0 1 h.nodes.length) ∧
    t.node f = some (a.member.function (fresh origin "a" 0 h).nodes.length) ∧
    t.node h.nodes.length = some (TargetSuper.proto (some 0) (h.nodes.length+1)) := by
  have built := TargetSuper.materialized origin "a" 0 h
  refine ⟨built.2.1,?_,(a.member.fresh _).2.1,?_⟩
  · rcases a with ⟨_,k⟩
    cases k <;> exact Heap.allocate_preserves built.2.2.2.1 _
  · rcases a with ⟨_,k⟩
    cases k <;> exact Heap.allocate_preserves built.2.2.1 _

/-- No syntactic early error. The closure object has already been allocated
when DefinePropertyOrThrow encounters the protected constructor property. -/
theorem Trial.refusal (a : Trial) (h : Store) :
    a.attempt h = some (.typeError,(a.before h).2) := by
  change Properties.applyOne .object (a.before h).2 (h.nodes.length+1) (key "prototype") (a.what.kind.request (a.before h).1) = _
  have hp : (a.before h).2.node (h.nodes.length+1) =
      some (constructor "a" 0 1 h.nodes.length) := (a.absent h).2.1
  rw [Properties.applyOne,hp]
  rcases a with ⟨par,k⟩
  cases k <;> rfl

theorem Trial.refused (a : Trial) (h : Store) :
    let (f,t) := a.before h
    Properties.Applies .object t (h.nodes.length+1) (key "prototype")
      (a.what.kind.request f) (.typeError,t) := Properties.applyOne_iff.mp (a.refusal h)

theorem Trial.locked (a : Trial) (h : Store) :
    ∃ o, (a.before h).2.node (h.nodes.length+1) = some o ∧
      o.own (key "prototype") = some (.data (.object h.nodes.length) false false false) :=
  ⟨_,(a.absent h).2.1,rfl⟩

structure State where
  heap : Store
  errors : TryCatch.World

def State.advance (s : State) (a : Trial) : State :=
  ⟨(a.before s.heap).2,SmIntrinsicError.next .typeError s.errors⟩

def execute (s : State) : List Text → Option State
  | [] => some s
  | x::xs => do
    let a ← decode x
    execute (s.advance a) xs

inductive Caught : State → List Text → State → Prop
  | nil : Caught s [] s
  | cons : Parsed x a →
      a.attempt s.heap = some (.typeError,(a.before s.heap).2) →
      Checked .typeError s.errors (s.advance a).errors →
      Caught (s.advance a) xs t → Caught s (x::xs) t

theorem execute_iff {s xs t} (ready : Ready s.errors) :
    execute s xs = some t ↔ Caught s xs t := by
  constructor
  · induction xs generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons x xs ih =>
      intro ok
      obtain ⟨a,src,ok⟩ := unpack ok
      exact .cons (decode_iff.mp src) (a.refusal _) (ready.checked _)
        (ih (ready.after _) ok)
  · intro ok
    clear ready
    induction ok with
    | nil => rfl
    | cons src _ _ _ ih => exact repack (decode_iff.mpr src) ih

theorem Caught.first {s x xs t} (ok : Caught s (x::xs) t) :
    ∃ a, Parsed x a ∧ Checked .typeError s.errors (s.advance a).errors ∧
      Caught (s.advance a) xs t := by
  cases ok with
  | cons src _ got rest => exact ⟨_,src,got,rest⟩

end JsProof.Test262.SmClassPrototype
