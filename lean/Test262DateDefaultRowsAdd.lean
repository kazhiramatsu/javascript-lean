import Test262DateDefaultRowsKey

/-! ApplyStringOrNumericBinaryOperator converts its two operands in order before testing for a string. Both occurrences of d refer to the same object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

def arith (h : Frame) (o : Origin) (c : Change) : Objects.Compound.Arithmetic Unit where
  conversion := ops h o c
  symbol := 0
  numeric := Compound.numeric
  compute := Compound.compute

def rhs : Option Nat → V
  | none => self
  | some n => num n

def reduced (v : Datum) : Option Nat → V
  | none => .primitive v
  | some n => num n

def Added (h : Frame) (o : Origin) (c : Change) (r : Option Nat) (d : Datum) :=
  Objects.Compound.Calculated (arith h o c) .add (area h o c) self (rhs r)
    (.normal (.primitive d),area h o c)

theorem added_order (h : Frame) (o : Origin) (c : Change) {r d}
    (done : Compound.compute .add (.primitive (c.output h.toHost)) (reduced (c.output h.toHost) r)
      = some (.normal (.primitive d))) : Added h o c r d := by
  have left : Objects.Compound.Converted (arith h o c) .add (area h o c) self
      (.normal (.primitive (c.output h.toHost)),area h o c) :=
    .normal (converted h o c) rfl
  have right : Objects.Compound.Converted (arith h o c) .add (area h o c) (rhs r)
      (.normal (reduced (c.output h.toHost) r),area h o c) := by
    cases r with
    | none => exact left
    | some n => exact Objects.Compound.convert_iff.mp rfl
  exact .done left right done

def plus (l r : Nat) : Option Datum := do
  let .normal (.primitive d) ← Compound.compute .add (num l) (num r) | none
  return d

theorem computed {l r d} (ok : plus l r = some d) :
    Compound.compute .add (num l) (num r) = some (.normal (.primitive d)) := by
  obtain ⟨result,found,last⟩ := Assign.bind_some_iff.mp ok
  cases result <;> try cases last
  rename_i v
  cases v <;> try cases last
  exact found

inductive Sum where
  | pair
  | suffix (s : Text)
  | natural (n : Nat)
  | addition (x y : Nat)
  deriving Lean.ToExpr

def Sum.numeric : Sum → Option Datum
  | .natural n => some (.number (.ofNat n))
  | .addition a b => plus a b
  | _ => none

def suffixMatches (n : Nat) (s : Text) :=
  decide (n < 10) && decide (ObjectBox.text (num n) = some s) && decide (s = [48+n])

theorem with_digit {n s} (ok : suffixMatches n s = true) (h : Host) :
    Text.Representable (h.ds ++ s) ∧
    Compound.compute .add h.text (num n) = some (.normal (.primitive (.text (h.ds ++ s)))) := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,spelling⟩ := Bool.and_eq_true_iff.mp left
  have eq := of_decide_eq_true right
  refine ⟨eq.symm ▸ (enough h).2 n (of_decide_eq_true small),?_⟩
  change (ObjectBox.text (num n)).bind (fun t => some (Objects.Completion.normal (Objects.Value.primitive (.text (h.ds ++ t))))) = _
  rw [of_decide_eq_true spelling]
  rfl

inductive Expected (h : Host) : Sum → Datum → Prop where
  | pair : Text.Representable (h.ds ++ h.ds) →
      Compound.compute .add h.text h.text = some (.normal (.primitive (.text (h.ds ++ h.ds)))) →
      Expected h .pair (.text (h.ds ++ h.ds))
  | suffix : Text.Representable (h.ds ++ s) →
      Compound.compute .add h.text (.primitive (.text s)) =
        some (.normal (.primitive (.text (h.ds ++ s)))) →
      Expected h (.suffix s) (.text (h.ds ++ s))
  | natural : Expected h (.natural n) (.number (.ofNat n))
  | addition : Compound.compute .add (num x) (num y) = some (.normal (.primitive d)) →
      Expected h (.addition x y) d

theorem expected {e : Sum} {d} (ok : e.numeric = some d) (h : Host) : Expected h e d := by
  cases e with
  | natural => cases ok; exact .natural
  | addition => exact .addition (computed ok)
  | _ => cases ok

end JsProof.Test262.DateDefaultRows
