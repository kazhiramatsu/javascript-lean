import ObjectIntlMathRangeResult
import Test262Reflexivity

/-!
Unicode CLDR 48 cardinal rules for seven languages (language_plural_rules.html). The bound on outcomes is deliberately for every operand tuple. For the reverse inclusion give normalized, ordinarily printable decimal witnesses with at most one fractional place.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralData
open MathRange (Category)

inductive Locale where
  | ar | en | fa | fr | gv | ko | sl
  deriving DecidableEq, Repr, Lean.ToExpr

def Locale.tag : Locale → String
  | .ar => "ar"
  | .en => "en"
  | .fa => "fa"
  | .fr => "fr"
  | .gv => "gv"
  | .ko => "ko"
  | .sl => "sl"

def locales : List Locale := [.ar,.en,.fa,.fr,.gv,.ko,.sl]

/-- CLDR operands i, f, v, e. As in CLDR the integer operand includes the exponent. -/
structure Operand where
  whole : Nat
  fraction : Nat := 0
  visible : Nat := 0
  exponent : Nat := 0
  deriving Repr, DecidableEq

def cardinal (l : Locale) (x : Operand) : Category :=
  match l with
  | .ar =>
    if x.fraction ≠ 0 then .other else
    if x.whole = 0 then .zero else
    if x.whole = 1 then .one else
    if x.whole = 2 then .two else
    if 3 ≤ x.whole % 100 ∧ x.whole % 100 ≤ 10 then .few else
    if 11 ≤ x.whole % 100 then .many else .other
  | .en => if x.whole = 1 ∧ x.visible = 0 then .one else .other
  | .fa => if x.whole = 0 ∨ x.whole = 1 ∧ x.fraction = 0 then .one else .other
  | .fr =>
    if x.whole = 0 ∨ x.whole = 1 then .one else
    if (x.exponent = 0 ∧ x.whole ≠ 0 ∧ x.whole % 1000000 = 0 ∧ x.visible = 0) ∨
        5 < x.exponent then .many else .other
  | .gv =>
    if x.visible ≠ 0 then .many else
    if x.whole % 10 = 1 then .one else
    if x.whole % 10 = 2 then .two else
    if x.whole % 100 = 0 ∨ x.whole % 100 = 20 ∨ x.whole % 100 = 40 ∨
        x.whole % 100 = 60 ∨ x.whole % 100 = 80 then .few else .other
  | .ko => .other
  | .sl =>
    if x.visible ≠ 0 then .few else
    if x.whole % 100 = 1 then .one else
    if x.whole % 100 = 2 then .two else
    if x.whole % 100 = 3 ∨ x.whole % 100 = 4 then .few else .other

def covered : Locale → Category → Bool
  | .ar, _ => true
  | _, .other => true
  | .ko, _ => false
  | _, .one => true
  | .gv, .two | .gv, .few | .gv, .many | .sl, .two | .sl, .few | .fr, .many => true
  | _, _ => false

theorem bounded (l : Locale) (x : Operand) : covered l (cardinal l x) = true := by
  cases l <;> unfold cardinal <;> dsimp only <;> repeat' first | rfl | split

def exampleOf : Locale → Category → Operand
  | .ar, .other => { whole := 100 }
  | .gv, .many => ⟨0,5,1,0⟩
  | .fr, .many => { whole := 1000000 }
  | .gv, .few => { whole := 20 }
  | _, .zero => { whole := 0 }
  | _, .one => { whole := 1 }
  | _, .two => { whole := 2 }
  | _, .few => { whole := 3 }
  | _, .many => { whole := 11 }
  | _, .other => { whole := 5 }

def Printable (x : Operand) : Prop :=
  x.exponent = 0 ∧ x.whole ≤ 1000000 ∧
  ((x.visible = 0 ∧ x.fraction = 0) ∨ (x.visible = 1 ∧ x.fraction = 5))

theorem witnessed (l : Locale) (c : Category) (ok : covered l c = true) :
    Printable (exampleOf l c) ∧ cardinal l (exampleOf l c) = c := by
  cases l <;> cases c <;> first
    | contradiction
    | exact ⟨⟨rfl,by decide,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
    | exact ⟨⟨rfl,by decide,Or.inr ⟨rfl,rfl⟩⟩,rfl⟩

def Reachable (l : Locale) (c : Category) : Prop :=
  ∃ x, Printable x ∧ cardinal l x = c

theorem available_iff (l : Locale) (c : Category) : covered l c = true ↔ Reachable l c := by
  constructor
  · exact fun ok => ⟨exampleOf l c,witnessed l c ok⟩
  · rintro ⟨x,_,rfl⟩
    exact bounded l x

/-- ECMA-402 17.3.2 step for pluralCategories. -/
def order : List Category := [.zero,.one,.two,.few,.many,.other]
def categories (supports : Category → Bool) := order.filter supports

def Matches (l : Locale) (supports : Category → Bool) : Prop :=
  ∀ c, supports c = true ↔ Reachable l c

theorem ordered {l : Locale} {supports : Category → Bool} (ok : Matches l supports) :
    categories supports = categories (covered l) := by
  unfold categories
  generalize order = xs
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have eq : supports c = covered l c := by
      have same := (ok c).trans (available_iff l c).symm
      cases h : supports c with
      | true => exact (same.mp h).symm
      | false =>
        cases h' : covered l c with
        | false => rfl
        | true => have yes := same.mpr h'; rw [h] at yes; contradiction
    rw [List.filter_cons,List.filter_cons,eq,ih]

end JsProof.Objects.Intl.PluralData
