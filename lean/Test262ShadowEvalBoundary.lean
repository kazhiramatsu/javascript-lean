import Test262ShadowGate
import Test262ErrorIdentityCreate
import Test262Number

/-!
PerformShadowRealmEval §§3.1.3, 3.1.5. Parse failures are reported
before evaluation. A nested eval failure occurs during evaluation and
therefore becomes a TypeError. The realm of the builtin function,
including a foreign builtin, determines the visible constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEval
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str fresh initial realm validate)
open ErrorIdentity (Target Kind)

inductive Failure where
  | syntax | typeError
  deriving Repr, Lean.ToExpr, DecidableEq

def Failure.kind : Failure → ErrorIdentity.Kind
  | .syntax => .basic .syntaxError
  | .typeError => .basic .typeError

def origin (foreign : Bool) : Target := if foreign then .other else .here

def constructorId (foreign : Bool) (e : Failure) := (origin foreign).ctor e.kind

theorem distinct_errors {a b : Bool} {x y : Failure} :
    constructorId a x = constructorId b y ↔ a = b ∧ x = y := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

/-- Project a fresh error to the internal brand and constructor read
that assert.throws observes. Error message and stack are not compared. -/
def Identifies (foreign : Bool) (e : Failure) :=
  ∀ h, ErrorIdentity.Ready h →
    let k := e.kind
    let error := ErrorIdentity.create h (origin foreign) k
    ErrorIdentity.Built h (origin foreign) k ∧
    ∀ call, Get call error.2 h.nodes.length ErrorIdentity.constructorKey error.1 2
      (.normal (.object (constructorId foreign e)),error.2)

theorem identifies (foreign : Bool) (e : Failure) : Identifies foreign e := by
  intro h ready
  let r := origin foreign
  have b := ErrorIdentity.built ready r e.kind
  refine ⟨b,?_⟩
  obtain ⟨_,_,_,_,node,live,_⟩ := b
  intro call
  have p := live.keeps _ _ (ErrorIdentity.linked r e.kind).2.1
  cases e <;> exact ⟨_,.parent node rfl rfl (.own p rfl),.data⟩

inductive SyntaxFault where
  | ellipsis | arguments | publicWord
  deriving Repr, Lean.ToExpr, DecidableEq

inductive NonCallable where
  | global | array | coercible | bare
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Cause where
  | number | reference | typed | error | nested (strict : Bool) (fault : SyntaxFault)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | early (fault : SyntaxFault)
  | abrupt (reason : Cause)
  | object (shape : NonCallable)
  | literal (value : Datum)
  | add
  | empty
  | block
  | declaration
  deriving Repr, Lean.ToExpr

inductive Exit where
  | abrupt (why : Cause)
  | object (shape : NonCallable)
  | value (v : Datum)
  | empty
  deriving Repr, Lean.ToExpr

inductive Answer where
  | error (foreign : Bool) (category : Failure)
  | value (x : Datum)
  deriving Repr, Lean.ToExpr, DecidableEq

def outward (foreign : Bool) : Exit → Answer
  | .abrupt _ | .object _ => .error foreign .typeError
  | .value x => .value x
  | .empty => .value .undef

def perform : Body → Except SyntaxFault Exit
  | .early bad => .error bad
  | .abrupt why => .ok (.abrupt why)
  | .object shape => .ok (.object shape)
  | .literal v => .ok (.value v)
  | .add => .ok (.value (.number (.ofNat 2)))
  | .empty | .block | .declaration => .ok .empty

theorem exact_add :
    NumberOps.Exact (.number (.ofNat 1)) 1 ∧
    ∃ x, perform .add = .ok (.value x) ∧ NumberOps.Exact x (1+1) :=
  ⟨rfl,_,rfl,rfl⟩

def evaluate (foreign : Bool) (body : Body) : Answer :=
  match perform body with
  | .error _ => .error foreign .syntax
  | .ok e => outward foreign e

inductive Evaluated (foreign : Bool) : Body → Answer → Prop where
  | parse : Identifies foreign .syntax →
      Evaluated foreign (.early bad) (.error foreign .syntax)
  | abrupt : Identifies foreign .typeError →
      Evaluated foreign (.abrupt reason) (.error foreign .typeError)
  | object : Identifies foreign .typeError →
      Evaluated foreign (.object shape) (.error foreign .typeError)
  | literal : Evaluated foreign (.literal x) (.value x)
  | add : NumberOps.Exact (.number (.ofNat 1)) 1 →
      NumberOps.Exact (.number (.ofNat 2)) (1+1) →
      Evaluated foreign .add (.value (.number (.ofNat 2)))
  | empty : Evaluated foreign .empty (.value .undef)
  | block : Evaluated foreign .block (.value .undef)
  | declaration : Evaluated foreign .declaration (.value .undef)

theorem evaluate_iff : evaluate foreign body = answer ↔ Evaluated foreign body answer := by
  refine ⟨?_,?_⟩
  · rintro rfl
    cases body with
    | early => exact .parse (identifies _ _)
    | abrupt => exact .abrupt (identifies _ _)
    | object => exact .object (identifies _ _)
    | literal => exact .literal
    | add => exact .add rfl rfl
    | empty => exact .empty
    | block => exact .block
    | declaration => exact .declaration
  · intro ok;cases ok <;> rfl

theorem parse_or_runtime (foreign strict : Bool) (bad : SyntaxFault) :
    evaluate foreign (.early bad) = .error foreign .syntax ∧
    evaluate foreign (.abrupt (.nested strict bad)) = .error foreign .typeError ∧
    constructorId foreign .syntax ≠ constructorId foreign .typeError :=
  ⟨rfl,rfl,fun eq => by cases (distinct_errors.mp eq).2⟩

theorem rejects_object (foreign : Bool) (shape : NonCallable) :
    evaluate foreign (.object shape) = .error foreign .typeError := rfl

theorem passes_primitive (foreign : Bool) (x : Datum) :
    evaluate foreign (.literal x) = .value x := rfl

end JsProof.Test262.ShadowEval
