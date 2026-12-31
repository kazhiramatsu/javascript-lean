import ObjectIntlCalendarChoiceResolve
import ObjectIntlKeywordOptions
import ObjectIntlNamedZoneOptions

/-!
Grammar and ordering witnesses for en or en-u-ca-value plus a
single optional own data property. The case check on an option is
structural and precedes canonicalization. A capital dotted I is
outside the ASCII production and cannot be normalized to i here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CalendarChoice
open Values (Text)
open Options (ascii)
open Numeral (Catalog Pick)
open Catalogue (supported)
open Language (parts)
open Locales (text)
open NumericAbrupt (Ready Caught)

def future := ["bangla","gujarati","kannada","marathi","odia","tamil","telugu","vikram"].map ascii

def within (s : Text) :=
  supported (Catalogue.keyword s) Catalogue.Era.extended ||
  supported (Catalogue.keyword s) (ascii "invalid" :: ascii "invalid2" :: future)

def valid (s : Text) := (Strings.allowed s && LocaleOptions.inType s) && within s

def wellFormed (q : Query) :=
  Keyword.permitted q.raw && decide ((parts q.raw).1 = en) &&
    decide (Keyword.extension .calendar (parts q.raw).2 = some q.clean.extension) &&
    q.ext.all valid && q.opt.all valid

def entries : Option Text → List (String × Value)
  | none => []
  | some x => [("calendar",text x)]

structure Read (q : Query) : Prop where
  rawString : Strings.allowed q.raw = true
  grammar : Language.Necessary q.raw
  base : (parts q.raw).1 = en
  extension : Keyword.Extension .calendar (parts q.raw).2 q.clean.extension
  allowed : ∀ x, q.ext = some x → valid x = true
  access : DateAccess.Visited (entries q.opt)
  explicit : ∀ x, q.opt = some x → Keyword.ReadOption .calendar x ∧ within x = true

theorem accessed {q} (ok : wellFormed q = true) : Read q := by
  rw [wellFormed,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Keyword.permitted,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨raw,no⟩,_⟩,base⟩,ext⟩,validExt⟩,validOpt⟩ := ok
  refine ⟨raw,Canonical.envelope no,base,Keyword.extension_ok ext,?_,DateAccess.visited _,?_⟩
  · intro x h
    rw [h] at validExt
    exact validExt
  · intro x h
    rw [h] at validOpt
    have yes : valid x = true := validOpt
    rw [valid,Bool.and_eq_true] at yes
    exact ⟨Keyword.read yes.1,yes.2⟩

def dotted := [304] ++ ascii "SO8601"

structure Illegal (s : Text) : Prop where
  earlier : Canonical.collectInput Canonical.Box.ops Filter.before (text en) =
    some (.normal [en],DateOffset.after true)
  converted : DateMirror.Selected "calendar" s ["localeMatcher","calendar"]
  rejected : LocaleOptions.inType s = false
  caught : ∀ h, Ready h → Caught h .range

theorem illegal {s} (ok : (Strings.allowed s && !LocaleOptions.inType s) = true) :
    Illegal s := by
  rw [Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨DateOffset.collected true,DateMirror.selected ok.1 _ _ ?_,ok.2,fun _ h => NumericAbrupt.caught h _⟩
  exact ⟨(Options.names .dateTime).drop 2,rfl⟩

theorem dotted_error : Illegal dotted := illegal (by kernel_rfl)

end JsProof.Objects.Intl.CalendarChoice
