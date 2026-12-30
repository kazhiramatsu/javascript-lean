import Test262Reflexivity
import Test262IntlSegmentOptionsRead
import Test262IntlChoiceExecute
import Test262IntlCanonicalData
import ObjectIntlBindingThree

/-!
The empty literal has no own granularity property. Both missing lookup and the defined shorthand values enter the existing option and resolved-slot machine. Triple binding consumes the explicit undefined and closes its iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOptions
open Values Objects


open GeneratorMeta (V Store)
open Intl.Options (select)
open Intl.Options.Choice (Input Target Initialized check chosen textValue)
open IntlChoice (execute Ready)
open Intl.Options.Triple (Full full)
open Intl.Options.Trials (materialized)

def optionKey := Target.granularity
def empty : Store := ⟨[{}, {}, {},{prototype:=some 0}],()⟩

def ReadDefault (expected : Text) :=
  empty.node 3 = some {prototype:=some 0} ∧
  (∀ call, Get call empty 3 optionKey.property.name (.object 3) 2 (.normal .undef,empty)) ∧
  (∀ id, select .segmenter Intl.Options.Coercion.reject 3 optionKey.property.name
    (Intl.Options.Choice.fromValue .granularity id .missing) optionKey.site.schedule empty =
    some (.normal (.accepted expected),empty))

theorem missing {s} (ok : check .granularity .missing s = true) : ReadDefault s := by
  have h : optionKey.defaultText = s := of_decide_eq_true ok
  subst s
  exact ⟨rfl,fun _ => get_iff.mpr rfl,fun _ => rfl⟩

structure Trial where
  input : Intl.Options.Choice.Input
  expected : Text

def row (s : Text) : Trial := ⟨.string s,s⟩
def appendRows (acc : List Trial) : List Text → List Trial
  | [] => acc
  | s::ss => appendRows (acc ++ [row s]) ss

theorem pushed (acc xs) : appendRows acc xs = acc ++ xs.map row := by
  induction xs generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons s xs ih => rw [appendRows,ih,List.append_assoc];rfl

def trials (p : Program) := appendRows [⟨.missing,p.fallback⟩] p.options
def refs : Nat → List Trial → List V
  | _,[] => []
  | n,_::ts => .object n :: refs (n+1) ts

theorem count (n ts) : (refs n ts).length = ts.length := by
  induction ts generalizing n with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

structure ResultOf (t : Trial) : Prop where
  bound : ∀ sym, Full sym (.object 3) (textValue t.expected) .undef
  value : Initialized .granularity t.input t.expected
  resolved : ∀ id brands slots, ∃ h, execute .granularity id t.input brands slots =
    some (.normal (textValue t.expected),h)

inductive Checked : Nat → List Trial → List V → Prop
  | done : Checked i [] []
  | step : ResultOf t → Checked (i+1) ts rest → Checked i (t::ts) (.object i::rest)

def admitted (t : Trial) := check .granularity t.input t.expected

theorem checked (ready : Ready .granularity) (i : Nat) {ts} (ok : List.all ts admitted = true) :
    Checked i ts (refs i ts) := by
  induction ts generalizing i with
  | nil => exact .done
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step ⟨fun sym => full sym _ _ _,chosen ok.1,
      IntlChoice.returns ready (chosen ok.1)⟩ (ih _ ok.2)

def verify (p : Program) :=
  decide (0 < p.options.length) && decide ((trials p).length ≤ Arrays.maxLength) &&
  (trials p).all admitted

structure Passed (p : Program) : Prop where
  active : Ready .granularity
  locale : IntlCanonical.PassedRow (.array []) []
  fallback : ReadDefault p.fallback
  nonempty : 0 < p.options.length
  build : ∀ sym, Intl.Options.Trials.Input sym (p.options.map textValue)
  iterate : ∀ sym, Intl.Options.Trials.Input sym (refs 13 (trials p))
  success : Checked 13 (trials p) (refs 13 (trials p))

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have ready : Ready .granularity := IntlChoice.ready (by kernel_rfl)
  obtain ⟨⟨nonempty,bound⟩,all⟩ := ok
  refine ⟨ready,IntlCanonical.passed rfl,?_,nonempty,fun sym => materialized _ _ ?_,
    fun sym => materialized _ _ ?_,checked ready 13 all⟩
  · rw [trials,pushed,List.singleton_append,List.all_cons,Bool.and_eq_true] at all
    exact missing all.1
  · rw [trials,pushed,List.singleton_append,List.length_cons,List.length_map] at bound
    rw [List.length_map]
    exact Nat.le_trans (Nat.le_succ _) bound
  · rw [count];exact bound

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSegmentOptions
