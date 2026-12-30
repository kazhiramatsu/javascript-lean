import Test262IntlDurationComponentsLex
import ObjectIntlDurationPatternOrder
import ObjectIntlListInput
import Test262IntlDurationPatternRun

/-!
A trial pairs a public formatting plan with a fresh DurationFormat and an original input literal. NumberFormat defaults are independent of the calculated duration settings. The caller supplies the literal order of external list elements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)
open Intl.Digits.Access (literal Entries)
open IntlDurationPattern (valid invoked direct Invoked)
open IntlDurationStyles (atOptions optionsId options)

inductive Language where
  | en | es

def Language.tag : Language → Text
  | .en => ascii "en"
  | .es => ascii "es"

structure StableTag (s : Text) : Prop where
  pair : s = ascii "en" ∨ s = ascii "es"
  syntactic : Intl.Language.Necessary s
  single : Intl.Language.parts s = (s,[])
  form : Intl.Canonical.normalized s = s

theorem tag (l : Language) : StableTag l.tag := by
  refine ⟨?_,Intl.Canonical.envelope ?_,?_,?_⟩
  · cases l <;> decide
  all_goals cases l <;> kernel_rfl

structure Trial where
  locale : Language
  input : Fields
  opts : Entries
  publicPlan : Plan

def configure (tr : Trial) :=
  match Styles.resolve (literal tr.opts) false with
  | some ⟨_,.ok s⟩ => some s
  | _ => none

def nativePlan (t : Trial) (s : Styles.Slots) := Spec.build colon s (direct t.input)

def verifyTrial (tr : Trial) : Bool :=
  valid tr.input && decide (tr.publicPlan.blocks.length ≤ Arrays.maxLength) &&
    match configure tr with
    | some s => Cells.equivalent (nativePlan tr s) tr.publicPlan
    | none => false

def Supports (tr : Trial) (s : Styles.Slots) :=
  Styles.Observed (atOptions (some tr.opts)) optionsId (literal tr.opts) false
    ⟨Intl.Options.names .duration,.ok s⟩

def renderedList (d : Cells.Data) (p : Plan) :=
  (buckets (Cells.env d) p).map (fun b => Objects.Value.primitive (.text (render b)))

structure Related (t : Trial) (s : Styles.Slots) : Prop where
  locale : StableTag t.locale.tag
  constructor : Supports t s
  method : Invoked false t.input
  agreement : Cells.Comparable (nativePlan t s) t.publicPlan
  preparedList : ∀ d sym, Intl.StringList.Builtin.Consumed sym (renderedList d t.publicPlan)
  assertion : ∀ (d : Cells.Data) sep,
    (clocked s Styles.ordered = true → sep = colon) → Cells.InOrder d t.publicPlan →
    render (Spec.parts (Cells.env d) (Spec.build sep s (direct t.input))) =
      Cells.direct d t.publicPlan

def PassedTrial (t : Trial) := ∃ s, Related t s

theorem successful {t : Trial} (ok : verifyTrial t = true) : PassedTrial t := by
  rw [verifyTrial,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨v,small⟩,rest⟩ := ok
  unfold configure at rest
  cases eq : Styles.resolve (literal t.opts) false with
  | none => rw [eq] at rest;cases rest
  | some a =>
    obtain ⟨ks,result⟩ := a
    rw [eq] at rest
    cases result with
    | error => cases rest
    | ok s =>
      have related : Cells.Comparable (nativePlan t s) t.publicPlan :=
        Cells.compared rest
      have chosen := Styles.resolved eq
      have order := (Styles.full chosen (s:=s) rfl).2
      refine ⟨s,tag _,?_,invoked v false,related,?_,?_⟩
      · unfold Supports
        rw [← order]
        exact options (x:=some t.opts) eq
      · intro d sym
        apply Intl.StringList.Builtin.consumed
        rw [renderedList,buckets,List.length_map,List.length_map]
        exact small
      · intro d sep time sorted
        have same : Spec.build sep s (direct t.input) = nativePlan t s := by
          cases h : clocked s Styles.ordered with
          | false => unfold nativePlan;rw [Spec.build,Spec.build,ordinary h sep colon]
          | true => rw [time h];rfl
        rw [same]
        exact related.result d sorted

end JsProof.Test262.IntlDurationComponents
