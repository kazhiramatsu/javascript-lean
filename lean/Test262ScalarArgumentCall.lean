import ObjectToDescriptor
import Test262BoxedRealm
import Test262Number
import Test262PropertyHelper
import Test262Methods

/-!
ToBoolean on ordinary values, typeof and Boolean.prototype.valueOf. Static Number predicates never call ToPrimitive on an object. There is no IsHTMLDDA exotic object in the source fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)

abbrev V := Objects.Value

inductive Predicate where
  | finite | integer | nan | safe
  deriving DecidableEq, Repr, Lean.ToExpr

def Predicate.key : Predicate → String
  | .finite => "isFinite"
  | .integer => "isInteger"
  | .nan => "isNaN"
  | .safe => "isSafeInteger"

theorem Predicate.listed (p : Predicate) :
    (⟨["Number"],p.key,p.key,1⟩ : Test262.Properties.Method) ∈ Test262.Properties.standard "Number" := by
  cases p
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

def Predicate.primitive : Predicate → Datum → Bool
  | .finite => NumberOps.isFinite
  | .integer => NumberOps.isInteger
  | .nan => NumberOps.isNaN
  | .safe => NumberOps.isSafeInteger

def Predicate.answer (p : Predicate) : V → Bool
  | .primitive d => p.primitive d
  | .object _ | .symbol _ => false

abbrev NonNumber (v : V) := ∀ n, v ≠ .primitive (.number n)

theorem Predicate.negative (p : Predicate) (bad : NonNumber v) : p.answer v = false := by
  cases v with
  | object | symbol => rfl
  | primitive d =>
    have fact := NumberOps.nonNumber (x:=d) (fun n eq => bad n (congrArg _ eq))
    cases p with
    | finite => exact fact.1
    | integer => exact fact.2.2.1
    | nan => exact fact.2.1
    | safe => exact fact.2.2.2

def boolean (x : V) := Objects.Properties.truthy x

theorem boxed (i : ObjectId) (p : Predicate) :
    boolean (.object i) = true ∧ p.answer (.object i) = false := ⟨rfl,rfl⟩

theorem symbol (i : SymbolId) (p : Predicate) :
    boolean (.symbol i) = true ∧ p.answer (.symbol i) = false := ⟨rfl,rfl⟩

theorem primitive (d : Datum) : boolean (.primitive d) = d.truth := rfl

inductive Call where
  | boolean | tag | valueOf | number (p : Predicate)
  deriving DecidableEq, Repr, Lean.ToExpr

def booleanName := ascii "boolean"

def serve (x : V) : Call → Datum
  | .boolean | .valueOf => .flag (boolean x)
  | .tag => .text booleanName
  | .number p => .flag (p.answer x)

inductive Returned (x : V) : Call → Datum → Prop where
  | boolean : Returned x .boolean (.flag (boolean x))
  | tag : Returned x .boolean (.flag b) → Returned x .tag (.text booleanName)
  | valueOf : Returned x .boolean (.flag b) → BoxedBrand.Linked .booleanValue →
      BoxedBrand.invoke .booleanValue BoxedBrand.baseSlots (.primitive (.flag b)) [] =
        .normal (.primitive (.flag r)) → Returned x .valueOf (.flag r)
  | numeric (p : Predicate) (n : Number) : x = .primitive (.number n) →
      Returned x (.number p) (.flag (p.primitive (.number n)))
  | rejected (p : Predicate) : NonNumber x → Returned x (.number p) (.flag false)

theorem invoked (b : Bool) : BoxedBrand.invoke .booleanValue BoxedBrand.baseSlots
    (.primitive (.flag b)) [] = .normal (.primitive (.flag b)) :=
  BoxedBrand.branded (.direct rfl) []

theorem returned (x : V) (c : Call) : Returned x c (serve x c) := by
  cases c with
  | boolean => exact .boolean
  | tag => exact .tag .boolean
  | valueOf => exact .valueOf .boolean (BoxedBrand.linked _) (invoked _)
  | number p =>
    cases x with
    | object | symbol => exact .rejected p (fun _ eq => by cases eq)
    | primitive d =>
      cases d with
      | number n => exact .numeric p n rfl
      | _ =>
        rw [serve,p.negative (fun _ eq => by cases eq)]
        exact .rejected p (fun _ eq => by cases eq)

theorem returned_iff : Returned x c y ↔ serve x c = y := by
  constructor
  · intro obtained
    cases obtained with
    | boolean | tag => rfl
    | valueOf inner _ eq =>
      cases inner
      rw [invoked] at eq
      cases eq
      rfl
    | numeric _ _ eq => rw [eq];rfl
    | rejected p bad => rw [serve,p.negative bad]
  · rintro rfl
    exact returned _ _

theorem Returned.unique (a : Returned x c y) (b : Returned x c z) : y = z :=
  (returned_iff.mp a).symm.trans (returned_iff.mp b)

end JsProof.Test262.ScalarArgument
