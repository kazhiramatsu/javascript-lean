import Test262IntlMathRangeRead
import Test262IntlRangeErrorsSetup
import ObjectIntlMathRangeResult

/-!
Check mathematical conversion before constructing the projected answer. The theorem quantifies over every input heap and every representable rendering. Reuse the range-error constructor model, its Number renderer and codec.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathRange
open Values Objects


open Intl.MathRange
open IntlRangeErrors (Setup)
open Intl.Options (ascii)
open IntlLocaleRange (codec)

def service : Method → Setup
  | .plural => .plural
  | _ => .number

def value (v : Literal) : Objects.Value := .primitive v.raw

def amount (codec : Strings.Codec) (d : Datum) :=
  match primitive codec (.primitive d) with
  | some (.normal a) => some a
  | _ => none

theorem amount_ok {ops : Strings.Ops S} {d : Datum} {a}
    (ok : amount ops.codec d = some a) (h : Heap S) :
    Converted ops h (.primitive d) (.normal a,h) := by
  have primitiveCall : Conversion.Exotic.Converts ops.conversion ops.toPrimitive h (some .number)
      (.primitive d) (.normal (.primitive d),h) := rfl
  refine .value primitiveCall ?_
  cases raw : primitive ops.codec (.primitive d) with
  | none => rw [amount,raw] at ok; cases ok
  | some c =>
    rw [amount,raw] at ok
    cases c <;> cases ok
    rfl

def safe (r : Row) :=
  match amount codec r.left.raw,amount codec r.right.raw with
  | some a,some b => !(a.bad || b.bad)
  | _,_ => false

def check (m : Method) (r : Row) :=
  safe r && decide (r.expected = ascii (expected m))

def verify (p : Program) := !p.rows.isEmpty && p.rows.all (check p.method)

theorem defined (x : Literal) : value x ≠ Objects.Value.undef := by
  cases x <;> intro h <;> cases h

variable {m : Method} {r : Row}

def Expected (m : Method) (r : Row) := r.expected = ascii (expected m)

def Accept (m : Method) (h : Heap Unit) (r : Row) (p : Pair) :=
  ∀ ops : Strings.Ops Unit, ops.codec = codec →
    Accepted m (service m).slots ops h (service m).receiver
      (value r.left) (value r.right) p.left p.right h

theorem valid (h : Heap Unit) (ok : check m r = true) :
    Expected m r ∧ ∃ p, Accept m h r p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.2,?_⟩
  have good := ok.1
  unfold safe at good
  cases left : amount codec r.left.raw with
  | none => rw [left] at good; cases good
  | some a =>
    cases right : amount codec r.right.raw with
    | none => rw [left,right] at good;cases good
    | some b =>
      rw [left,right] at good
      refine ⟨⟨a,b⟩,?_⟩
      intro ops same
      have ready : (service m).slots (service m).receiver m.base.service.name = true := by
        have matchType : m.base.service = (service m).service := by cases m <;> rfl
        rw [matchType];exact (service m).prepared.brand
      have given : Intl.Endpoints.missing (value r.left) (value r.right) = false :=
        decide_eq_false (fun bad => bad.elim (defined r.left) (defined r.right))
      apply (accepted_iff ready given
        (amount_ok (ops:=ops) (d:=r.left.raw) (a:=a) (by rw [same];exact left) h)
        (amount_ok (ops:=ops) (d:=r.right.raw) (a:=b) (by rw [same];exact right) h)).mpr
      exact (Bool.not_eq_true' _).mp good

end JsProof.Test262.IntlMathRange
