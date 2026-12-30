import ObjectIntlConstruction
import ObjectStringConversion
import ObjectTemporal

/-!
Temporal §§15.6.8 and 15.6.11–13. ToDateTimeFormattable preserves the object if an eligible internal slot is present. The same-type test checks slot inclusion in this order, even if several slots coexist. Only the seven specified slots count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateKind
open Temporal (carries Family)
open Values (Number)

def kinds : List Family :=
  [.date,.time,.dateTime,.zonedDateTime,.yearMonth,.monthDay,.instant]

def supported (slots : Temporal.Slots) (v : Value) :=
  kinds.any (fun f => carries slots f v)

def same (slots : Temporal.Slots) (x y : Value) :=
  supported slots x && supported slots y &&
    kinds.all (fun f => !carries slots f x || carries slots f y)

def conflict (slots : Temporal.Slots) (x y : Value) :=
  (supported slots x || supported slots y) && !same slots x y

variable {slots : Temporal.Slots} {x y : Value} {f : Family}

theorem eligibility : f ∈ kinds ↔ f ≠ .duration := by cases f <;> decide +kernel

theorem identified (declared : f ≠ .duration) (has : carries slots f x = true) :
    supported slots x = true := by
  unfold supported
  cases f <;> try exact False.elim (declared rfl)
  all_goals unfold kinds; simp only [List.any_cons,has,Bool.true_or,Bool.or_true]

theorem distinct (declared : f ≠ .duration) (has : carries slots f x = true)
    (missing : carries slots f y = false) : conflict slots x y = true := by
  have seen := identified declared has
  rw [conflict,seen,Bool.true_or,Bool.true_and]
  cases h : same slots x y with
  | false => rfl
  | true =>
    rw [same,Bool.and_eq_true] at h
    have wanted := (Values.checked_all ..).mp h.2 f (eligibility.mpr declared)
    rw [has,missing] at wanted
    cases wanted

theorem numberRight (yes : supported slots x = true) (n : Number) :
    conflict slots x (.primitive (.number n)) = true := by
  rw [conflict,same,yes]
  rfl

theorem numberLeft (yes : supported slots y = true) (n : Number) :
    conflict slots (.primitive (.number n)) y = true := by
  rw [conflict,same,yes]
  rfl

variable {S : Type} {h : Heap S} {ops : Strings.Ops S}

def box (n : Number) := Value.primitive (.number n)

def convert (slots : Temporal.Slots) (ops : Strings.Ops S) (h : Heap S) (v : Value) :=
  if supported slots v then some (.normal v,h)
  else (Strings.toNumber ops h v).map (fun out => out.map box)

inductive Converted (slots : Temporal.Slots) (ops : Strings.Ops S) (h : Heap S)
    (x : Value) : Value → Heap S → Prop where
  | slot : supported slots x = true → Converted slots ops h x x h
  | number : supported slots x = false →
      Strings.Coerced ops h x .number ops.codec.asNumber (.normal n,t) →
      Converted slots ops h x (box n) t

theorem convert_iff {t : Heap S} : convert slots ops h x = some (.normal y,t) ↔ Converted slots ops h x y t := by
  constructor
  · intro ok
    cases supportedX : supported slots x with
    | true =>
      rw [convert,supportedX,ite_eq_left rfl] at ok
      cases ok
      exact .slot supportedX
    | false =>
      rw [convert,supportedX,ite_eq_right (by decide : false ≠ true)] at ok
      obtain ⟨⟨c,u⟩,got,eq⟩ := Assign.map_some ok
      cases c <;> cases eq
      exact .number supportedX (Strings.coerce_iff.mp got)
  · intro e
    cases e with
    | slot present => rw [convert,present];rfl
    | number absent path => rw [convert,absent,ite_eq_right (by decide : false ≠ true),Strings.toNumber,
        Strings.coerce_iff.mpr path];rfl

end JsProof.Objects.Intl.DateKind
