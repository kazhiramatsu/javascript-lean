import Test262IntlChoiceExecute
import Test262IntlChoiceRead
import ObjectIntlChoicePair

/-!
Arrays of literal rows are finite, dense and unmodified. The outer
literal carries a distinct identity per pair. Each inner pair gets a
private projection because no element is observed across iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlChoice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl.Options.Choice (Target Input textValue)
open Intl.Options.Range (test Denied denied)
open Intl.Options.Choice (check chosen Initialized Pair pair)
open IntlConstruction (bound)

def rows : Nat → List Trial → List V
  | _,[] => []
  | i,_::tail => .object i :: rows (i+1) tail

theorem rowCount (i : Nat) (ts : List Trial) : (rows i ts).length = ts.length := by
  induction ts generalizing i with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih (i+1))

structure PassedRow (k : Target) (t : Trial) : Prop where
  destructured : ∀ sym, Pair sym t.input.value (textValue t.expected)
  chosenSlot : Initialized k t.input t.expected
  sameValue : ∀ id brands slots, ∃ h,
    execute k id t.input brands slots = some (.normal (textValue t.expected),h)

inductive Visited (k : Target) : Nat → List Trial → List V → Prop where
  | done : Visited k i [] []
  | more : PassedRow k t → Visited k (i+1) ts rest → Visited k i (t::ts) (.object i::rest)

theorem each {k : Target} (active : Ready k) (i : Nat) {ts : List Trial}
    (ok : ts.all (fun t => check k t.input t.expected) = true) :
    Visited k i ts (rows i ts) := by
  induction ts generalizing i with
  | nil => exact .done
  | cons t rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .more ⟨fun sym => pair sym _ _,chosen ok.1,returns active (chosen ok.1)⟩ (ih _ ok.2)

def tail (k : Target) : Option Text → Bool
  | none => true
  | some bad => decide (k = .granularity) && test k.site k.property [textValue bad]

def Rejection (k : Target) : Option Text → Prop
  | none => True
  | some bad => k = .granularity ∧ Denied k.site k.property [textValue bad]

theorem caught {k extra} (ok : tail k extra = true) : Rejection k extra := by
  cases extra with
  | none => trivial
  | some bad =>
    rw [tail,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,denied ok.2⟩

def verify (p : Program) :=
  bound p.target.owner (realm p.target) &&
    !p.trials.isEmpty && decide (p.trials.length ≤ Arrays.maxLength) &&
    p.trials.all (fun t => check p.target t.input t.expected) && tail p.target p.extra

structure Passed (p : Program) : Prop where
  service : Ready p.target
  nonempty : p.trials.isEmpty = false
  iterated : ∀ sym, Intl.Options.Trials.Input sym (rows 13 p.trials)
  checked : Visited p.target 13 p.trials (rows 13 p.trials)
  last : Rejection p.target p.extra

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  have selected := ready ok.1.1.1.1
  refine ⟨selected,ok.1.1.1.2,fun sym => Intl.Options.Trials.materialized sym _ ?_,
    each selected _ ok.1.2,caught ok.2⟩
  rw [rowCount]
  exact ok.1.1.2

end JsProof.Test262.IntlChoice
