import Test262IntlPluralTextSpace
import ObjectIntlPluralExact

/-!
ECMA-402 16.5.16. Support the unsigned integer branch of StringIntlMV using the UTF-16 StringNumericLiteral reader. Decimal mantissas must be exact and unscaled. Hex, binary and octal inputs have a separate arbitrary-precision integer branch. Enforce a small magnitude before lifting the result to an Intl mathematical value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralText
open Values Objects


open Intl.PluralExact (Rules single double)
open Intl.MathRange (Amount)
open Intl (Service enter Slots accepts)
open NumericText (trim parse)

def literal (s : Text) : Option Nat := do
  let n ← match parse s with
    | some (.integer n) => some n
    | some (.decimal false n 0) => some n
    | _ => none
  guard (n < 2^20)
  return n

def lift : Objects.Value → Option (Objects.Completion Amount)
  | .primitive (.text s) =>
      (literal (trim s)).map (fun n => .normal (.integer (.ofNat n)))
  | _ => none

def text (s : Text) := Objects.Value.primitive (.text s)

variable {slots : Slots} {i : ObjectId} {ops : Strings.Ops S} {h : Heap S} {n m w : Nat}
  {s t : Text}

def asAmount (ops : Strings.Ops S) (h : Heap S) (v : Objects.Value) :=
  Strings.coerce ops h v .number lift

def Exact (s : Text) (n : Nat) := literal (trim s) = some n

theorem converted (ok : Exact s n) :
    asAmount ops h (text s) = some (.normal (.integer (.ofNat n)),h) := by
  apply Strings.coerce_iff.mpr
  have primitive : Conversion.Exotic.Converts ops.conversion ops.toPrimitive h (some .number)
      (text s) (.normal (text s),h) := rfl
  refine .value primitive ?_
  rw [Exact] at ok
  rw [text,lift,ok];rfl

def select (rules : Rules) (slots : Slots) (ops : Strings.Ops S) (h : Heap S)
    (i : ObjectId) (s : Text) :=
  enter slots Service.plural.name (.object i) [text s] h fun _ vs u =>
    Outcome.after (asAmount ops u (vs.headD .undef)) fun x v =>
      some (.normal (Intl.PluralExact.resolve rules x),v)

def selectRange (rules : Rules) (slots : Slots) (ops : Strings.Ops S) (h : Heap S)
    (i : ObjectId) (s t : Text) (p : ObjectId) :=
  enter slots Service.plural.name (.object i) [text s,text t] h fun _ vs u =>
    let (a,b) := Intl.Endpoints.pair vs
    if Intl.Endpoints.missing a b then some (.typeError,u)
    else Outcome.after (asAmount ops u a) fun x v =>
      Outcome.after (asAmount ops v b) fun y z =>
        Intl.MathRange.finish p (fun pair state => some (.normal (rules.range pair),state)) x y z

theorem selected (ready : slots i Service.plural.name = true) (ok : Exact s n) (rules : Rules) :
    select rules slots ops h i s = some (.normal (rules.cardinal (.ofNat n)),h) := by
  rw [select,accepts ready]
  change Outcome.after (asAmount ops h (text s)) _ = _
  rw [converted ok]; rfl

theorem ranged (ready : slots i Service.plural.name = true) (start : Exact s n) (stop : Exact t m)
    (rules : Rules) (p) :
    selectRange rules slots ops h i s t p =
      some (.normal (rules.range ⟨.integer (.ofNat n),.integer (.ofNat m)⟩),h) := by
  rw [selectRange,accepts ready]
  change Outcome.after (asAmount ops h (text s)) _ = _
  rw [converted start]
  change Outcome.after (asAmount ops h (text t)) _ = _
  rw [converted stop]; rfl

def valid (n : Nat) (s : Text) := clean s && decide (literal s = some n)

theorem exact_plain (yes : valid n s = true) : Exact s n := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at yes
  rw [Exact,trimmed yes.1]
  exact yes.2

theorem exact_space (yes : valid n s = true) (blank : NumericText.space w = true) (front back) :
    Exact (pad s w front back) n := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at yes
  rw [Exact,padding yes.1 blank]
  exact yes.2

end JsProof.Test262.IntlPluralText
