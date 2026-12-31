import ObjectIntlNumberRebuildService
import Test262IntlNumberRebuildRead
import Test262IntlPlainNumberInput

/-!
The two constants are evaluated before all calls, including
the cases without explicit values. All calls, in source order,
use the same implementation for locale data and partitioning.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberRebuild
open Values Objects


open Intl.NumberRebuild (Amount Data Equal equal)
open Intl.Round (Decimal)
open IntlPlainNumber (literal FromLiteral converted)

def read (a b : Decimal) : Operand → Option Amount
  | .missing => some .nan
  | .first => some (.decimal a)
  | .second => some (.decimal b)
  | .literal v => (literal v).map Amount.decimal

inductive Enter (a b : Decimal) : Operand → Amount → Prop where
  | missing : (∀ codec : Strings.Codec, codec.asNumber .undef = some (.normal .nan)) →
      Enter a b .missing .nan
  | first : Enter a b .first (.decimal a)
  | second : Enter a b .second (.decimal b)
  | direct : FromLiteral v x → Enter a b (.literal v) (.decimal x)

theorem enter {a b v x} (ok : read a b v = some x) : Enter a b v x := by
  cases v with
  | missing => cases ok;exact .missing (fun _ => rfl)
  | first => cases ok;exact .first
  | second => cases ok;exact .second
  | literal l =>
    cases got : literal l with
    | none => rw [read,got] at ok;cases ok
    | some y =>
      rw [read,got] at ok
      cases ok
      exact .direct (converted got)

def checks (a b : Decimal) (c : Call) := (read a b c.operand).isSome

inductive Complete (d : Data) (a b : Decimal) : List Call → Nat → Prop where
  | done : Complete d a b [] 0
  | step {c : Call} : Enter a b c.operand x → Equal d c.locale c.config x →
      Complete d a b cs n → Complete d a b (c::cs) (n+1)

theorem complete {a b : Decimal} {cs : List Call} (ok : cs.all (checks a b) = true)
    (d : Data) : Complete d a b cs cs.length := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have yes := ok.1
    cases got : read a b c.operand with
    | none => rw [checks,got] at yes;cases yes
    | some x => exact .step (enter got) (equal ..) (ih ok.2)

def verify (p : Program) :=
  match literal p.first, literal p.second with
  | some a,some b => !p.calls.isEmpty && p.calls.all (checks a b)
  | _,_ => false

def Passed (p : Program) :=
  p.calls.isEmpty = false ∧ ∃ a b, FromLiteral p.first a ∧ FromLiteral p.second b ∧
    ∀ d, Complete d a b p.calls p.calls.length

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases one : literal p.first with
  | none => rw [verify,one] at ok;cases ok
  | some a =>
    cases two : literal p.second with
    | none => rw [verify,one,two] at ok;cases ok
    | some b =>
      rw [verify,one,two] at ok
      dsimp only at ok
      rw [Bool.and_eq_true,Bool.not_eq_true'] at ok
      exact ⟨ok.1,_,_,converted one,converted two,complete ok.2⟩

end JsProof.Test262.IntlNumberRebuild
