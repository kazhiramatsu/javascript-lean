import ObjectIntlLocaleOriginalEntry
import ObjectIntlRecord
import ObjectIntlTagOrderEntries

/-!
A small family of ordinary data bags. Field order in Object.entries is
construction order. Constructor reads follow GetOption order instead.
Show both projections use the same ordinary object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOriginal
open Values (Text)
open Locales (text)
open Options (ascii field)
open Options.Record (Bag initial read fetched)
open LocaleOptions (Kind)

inductive Changes where
  | dated (region calendar : Text)
  | full (language script region numbering : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Item := LocaleOptions.Kind × Text

def Changes.settings : Changes → List Item
  | .dated r c => [(.region,r),(.calendar,c)]
  | .full l s r n => [(.language,l),(.script,s),(.region,r),(.numbering,n)]

def choose (x : Item) := (x.1.name,text x.2)
def Changes.properties (a : Changes) := a.settings.map choose
def Changes.bag (a : Changes) : Bag := a.properties.reverse
def Changes.fields (a : Changes) : Enumerate.Fields :=
  a.properties.map fun p => (ascii p.1,p.2)

theorem table (a : Changes) : Options.Record.table a.bag = TagOrder.table (some 0) a.fields := by
  cases a <;> rfl

theorem ordinary (a : Changes) : TagOrder.ordinary a.fields = true := by cases a <;> rfl
theorem small (a : Changes) : a.fields.length ≤ Arrays.maxLength := by
  cases a with
  | dated => change 2 ≤ Arrays.maxLength; decide
  | full => change 4 ≤ Arrays.maxLength; decide

theorem entries (a : Changes) : TagOrder.Entries a.fields :=
  TagOrder.entries (ordinary a) (small a)

def optionsOK (b : Bag) (x : Item) :=
  decide (read b x.1.name = text x.2) && Strings.allowed x.2 && x.1.admits x.2

def valid (a : Changes) := a.settings.all (optionsOK a.bag)

def Visits (b : Bag) (x : Item) : Prop :=
  x.1.Valid x.2 ∧
  (∀ call, Get call (initial b) 1 (field x.1.name) (.object 1) 2
    (.normal (text x.2),initial b)) ∧
  ∀ strings, Strings.Coerced strings (initial b) (text x.2)
    .string strings.codec.asText (.normal x.2,initial b)

theorem visits {a} (ok : valid a = true) : ∀ x ∈ a.settings, Visits a.bag x := by
  intro x member
  have yes : optionsOK a.bag x = true := (Values.checked_all _ _).mp ok x member
  rw [optionsOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  refine ⟨LocaleOptions.Kind.admits_iff.mp yes.2,fun call => ?_,
    fun ops => LocaleSlot.primitive ops _ yes.1.2⟩
  rw [← yes.1.1]
  exact fetched _ _ _

inductive Reads (b : Bag) (call : Calls Unit) : List String → Prop where
  | done : Reads b call []
  | step : Get call (initial b) 1 (field k) (.object 1) 2 (.normal (read b k),initial b) →
      Reads b call ks → Reads b call (k::ks)

theorem reads (b : Bag) (call : Calls Unit) (ks : List String) : Reads b call ks := by
  induction ks with
  | nil => exact .done
  | cons k ks ih => exact .step (fetched b k call) ih

end JsProof.Objects.Intl.LocaleOriginal
