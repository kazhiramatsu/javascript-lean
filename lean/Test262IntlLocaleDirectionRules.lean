import ObjectIntlLocaleDirection
import Test262Reflexivity

/-!
The role of CLDR data is explicit per observation. When a script is missing the comparison follows for every possible likely-subtag table. For two unlisted scripts the assertions permit either unknown or right-to-left.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleDirection
open Values Objects


open Intl.LocaleDirection (Tag Data Maximal maximize direction)
open Intl.LocaleDirection (Prepared prepared observed)

def literal (language : String) (writing : Option String := none) : Tag :=
  ⟨language,writing,none⟩

def languages := ["und","en","ar","tlh","qfz"]

def cldr : String → Option Bool
  | "Latn" | "Guru" => some false
  | "Arab" => some true
  | _ => none

/-- A concrete model on the seven observed missing-script tags.
    No table contents are needed by the missing-script comparison proof. -/
def add (t : Tag) : Option Maximal :=
  match t.name with
  | "und" | "en" => some ⟨"en","Latn","US"⟩
  | "ar" => some ⟨"ar","Arab","EG"⟩
  | "pa" => some ⟨"pa","Guru","IN"⟩
  | "pa-PK" => some ⟨"pa","Arab","PK"⟩
  | _ => none

def sample : Data := ⟨add,cldr⟩

inductive Question where
  | fixed (wanted : Option Bool)
  | notLeft
  | invariant
  | noScript
  deriving DecidableEq, Repr, Lean.ToExpr

structure Trial where
  tag : Tag
  question : Question
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The reference procedure returns undefined on no result. 'leftDefault'
    is a separate observation model of always reporting a string. -/
def report (leftDefault : Bool) (answer : Option Bool) : Option Bool :=
  if leftDefault then some (answer.getD false) else answer

def Trial.assertions (r : Trial) (d : Data) (leftDefault : Bool) : List Bool :=
  let dir := report leftDefault (direction d r.tag)
  let max := maximize d r.tag
  match r.question with
  | .fixed expected => [decide (dir = expected)]
  | .notLeft => [decide (dir = some true ∨ dir = none)]
  | .noScript => [decide (max.writing = none)]
  | .invariant =>
    decide (dir = report leftDefault (direction d max)) ::
      if max.writing.isNone then [decide (dir = none)] else []

def assumptions (d : Data) (t : Tag) (q : Question) : Prop :=
  match q with
  | .invariant => True
  | .fixed _ =>
    match t.writing with
    | none => d.add t = none
    | some s => d.rtl s = cldr s
  | .notLeft =>
    match t.writing with
    | none => False
    | some s => d.rtl s ≠ some false
  | .noScript => d.add t = none

def policy (t : Tag) : Question → Bool
  | .invariant | .noScript => t.writing.isNone
  | .notLeft => t.writing.isSome
  | .fixed wanted => decide (t.writing.bind cldr = wanted)

instance assumptionsDecidable (d : Data) (t : Tag) (q : Question) : Decidable (assumptions d t q) := by
  unfold assumptions
  cases q <;> dsimp only <;> first | infer_instance | split <;> infer_instance

def Trial.admitted (r : Trial) :=
  r.tag.accepted && policy r.tag r.question &&
    decide (assumptions sample r.tag r.question)

theorem all_true (d : Data) (t : Tag) (q : Question) (approved : policy t q = true)
    (facts : assumptions d t q) :
    ((Trial.mk t q).assertions d false).all id = true := by
  cases q with
  | invariant =>
    have absent := Option.isNone_iff_eq_none.mp approved
    have same := Intl.LocaleDirection.missing absent d
    change (decide (direction d t = direction d (maximize d t)) ::
      (if (maximize d t).writing.isNone then [decide (direction d t = none)] else [])).all id = true
    rw [decide_eq_true same.1]
    split
    next empty =>
      rw [decide_eq_true (same.2 (Option.isNone_iff_eq_none.mp empty))]
      rfl
    next => rfl
  | noScript =>
    change d.add t = none at facts
    have direct : maximize d t = t := by rw [maximize,facts]
    change [decide ((maximize d t).writing = none)].all id = true
    rw [direct,decide_eq_true (Option.isNone_iff_eq_none.mp approved)]
    rfl
  | fixed expected =>
    have label : t.writing.bind cldr = expected := of_decide_eq_true approved
    have same : direction d t = expected := by
      rw [← label,direction]
      rw [assumptions] at facts
      cases source : t.writing with
      | none =>
        rw [source] at facts
        rw [show d.add t = none from facts]
        rfl
      | some s => rw [source] at facts; exact facts
    change [decide (direction d t = expected)].all id = true
    rw [decide_eq_true same]
    rfl
  | notLeft =>
    have either : direction d t = some true ∨ direction d t = none := by
      rw [assumptions] at facts
      cases source : t.writing with
      | none => rw [source] at facts; exact False.elim facts
      | some s =>
        rw [source] at facts
        rw [Intl.LocaleDirection.explicit source d]
        cases found : d.rtl s with
        | none => exact Or.inr rfl
        | some v =>
          cases v
          · exact False.elim (facts found)
          · exact Or.inl rfl
    change [decide (direction d t = some true ∨ direction d t = none)].all id = true
    rw [decide_eq_true either]
    rfl

end JsProof.Test262.IntlLocaleDirection
