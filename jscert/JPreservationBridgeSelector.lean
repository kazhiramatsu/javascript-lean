import JPreservationBridgeMark
import NumberPrecision

/-!
The modern search uses equality on parsed literals. The ES5 test
compares JavaScript values. Exactness of numeric keys is essential
to that agreement, since distinct integer spellings can round to the
same Number. Non-numeric selectors use equality of primitive values.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)

def keyOK : Constant → Prop
  | .number n => n ≤ 2^53
  | _ => True

instance (x : Constant) : Decidable (keyOK x) := by cases x <;> unfold keyOK <;> infer_instance

abbrev Selector := {x : Constant // keyOK x}

def Selector.value (a : Selector) := a.val.value

def Selector.code (a : Selector) : Switch.Key :=
  ⟨Series.expr a.val.term,Series.expr_typed a.val.literal⟩

def Selector.raw (a : Selector) : Switch.Val :=
  ⟨scalar a.value,(Value.primitive (s := nilV) a.val.literal.value).typed⟩

theorem Selector.source (a : Selector) : Source .t_expr a.code.val :=
  Series.expr_source a.val.literal

theorem Selector.info (a : Selector) (strict : Bool) :
    annotate (flag strict) [] a.code.val = a.code.val ∧ collectVars a.code.val = [] := by
  obtain ⟨same,no⟩ := Series.literal_info strict a.val.literal
  simp [code,Series.expr,annotate,collectVars,same,no]

theorem Selector.fetched (a : Selector) (h : Start cfg st cx) :
    Switch.KeyRead cfg st cx a.code a.raw :=
  Switch.key_read h.bridge h.state h.context (.literal a.val.literal)

theorem Selector.clean (a : Selector) : a.raw.val.ok = true := a.val.literal.value.clean

theorem Selector.test (a b : Selector) :
    strictEq a.raw.val b.raw.val = true ↔ a.value = b.value := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  cases x <;> cases y
  · rename_i i j
    have eq := Values.Number.strict_int_iff (a := Int.ofNat i) (b := Int.ofNat j) hx hy
    change (Values.Number.ofInt (Int.ofNat i)).strictEqual (Values.Number.ofInt (Int.ofNat j)) =
      true ↔ Scalar.num i = Scalar.num j
    rw [eq,Scalar.num.injEq]
    exact Int.ofNat.injEq i j |>.to_iff
  all_goals
    change (scalar _ == scalar _) = true ↔ _
    rw [T.beq_iff,same_scalar]
    simp only [value,Constant.value,Scalar.datum,reduceCtorEq,Values.Datum.flag.injEq,
      Values.Datum.text.injEq,Scalar.bool.injEq,Scalar.text.injEq]

theorem Selector.yes {a b : Selector} (eq : a.value = b.value) :
    strictEq a.raw.val b.raw.val = true := (a.test b).mpr eq

theorem Selector.no {a b : Selector} (ne : a.value ≠ b.value) :
    strictEq a.raw.val b.raw.val = false :=
  Bool.eq_false_iff.mpr (fun yes => ne ((a.test b).mp yes))

def selector (v : Scalar) : Option (Image Selector.value v) := do
  let a ← constant v
  if h : keyOK a.val then return ⟨⟨a.val,h⟩,a.property⟩ else none

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
