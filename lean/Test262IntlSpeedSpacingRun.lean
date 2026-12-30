import Test262IntlSpeedSpacingRead
import Test262IntlSpeedRun
import ObjectIntlSpeedSpacingFits

/-!
For every width-specific spacing policy the number 1 probe supplies
exactly the literals needed by all six inputs. The labels and number
spelling have to match the source independently of those literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeedSpacing
open Values Objects


open Intl.Speed
open Intl.SpeedSpacing
open Intl.Sign (Parts)
open IntlSpeed (allWidths every Each Observed input observed)

abbrev Spaces := Width → Spacing

def checkText (l : Place) (r : FormatRow) :=
  allWidths fun w => decide (r.2.select w = stamped l w r.1)

def checkLabels (l : Place) (ns : Table Names) :=
  allWidths fun w => decide (ns.select w = required l w)

def checkParts (l : Place) (r : PartsRow) := decide (r.2 = r.1.numeral l.locale)

def verify : Bool → Program → Bool
  | false,.string l rs => IntlSpeed.complete rs && rs.all (checkText l)
  | true,.parts l rs ns => decide (rs.map Prod.fst = inputs) && checkLabels l ns && rs.all (checkParts l)
  | _,_ => false

def built (q : Width → α) : Table α := ⟨q .short,q .narrow,q .long⟩
theorem selected (q : Width → α) (w) : (built q).select w = q w := by cases w <;> rfl

def TextCase (l : Place) (r : FormatRow) (sp : Spaces) :=
  let expected := built fun w => interpolate l w r.1 (gaps w (sp w))
  Each r.1 ∧
  Intl.TagOrder.Entries (expected.fields (fun s => .primitive (.text s))) ∧
  ∀ w, r.2.select w = stamped l w r.1 ∧
    rendered l.locale .speed w r.1 (sp w) = expected.select w

def PartsCase (l : Place) (r : PartsRow) (ns : Table Names) (sp : Spaces) :=
  let expected := built fun w => addUnitParts r.2 (gaps w (sp w)) (ns.select w)
  Each r.1 ∧ r.2 = r.1.numeral l.locale ∧
  (∀ f : Parts → Objects.Value, Intl.TagOrder.Entries (expected.fields f)) ∧
  ∀ w, ns.select w = required l w ∧
    parts l.locale .speed w r.1 (sp w) = expected.select w ∧ Observed (expected.select w)

def Setup (l : Place) :=
  Each .probe ∧ ∀ (sp : Spaces) w, Probe l w (sp w) ∧ Intl.Speed.Created l.locale .speed w ∧
    ∀ x, Admitted (sp w) → Text.Representable (rendered l.locale .speed w x (sp w))

def Passed : Bool → Program → Prop
  | false,.string l rs =>
    Setup l ∧ rs.map Prod.fst = inputs ∧ ∀ sp, ∀ r ∈ rs, TextCase l r sp
  | true,.parts l rs ns =>
    Setup l ∧ rs.map Prod.fst = inputs ∧ ∀ sp, ∀ r ∈ rs, PartsCase l r ns sp
  | _,_ => False

theorem setup (l : Place) : Setup l :=
  ⟨input _,fun _ _ => ⟨probed _ _ _,Intl.Speed.created _ _ _,fun x valid => representable l _ x valid⟩⟩

theorem verified {mode p} (ok : verify mode p = true) : Passed mode p := by
  cases mode <;> cases p <;> try contradiction
  case false.string l rs =>
    obtain ⟨full,checked⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨setup _,of_decide_eq_true full,?_⟩
    intro sp r mem
    refine ⟨input _,Table.entries _ _,?_⟩
    intro w
    exact ⟨of_decide_eq_true (every ((checked_all _ rs).mp checked r mem) w),
      (expand l w r.1 (sp w)).trans (selected (fun u => interpolate l u r.1 (gaps u (sp u))) w).symm⟩
  case true.parts l rs ns =>
    obtain ⟨⟨full,labelsOK⟩,checked⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨setup _,of_decide_eq_true full,?_⟩
    intro sp r mem
    have digits : r.2 = r.1.numeral l.locale := of_decide_eq_true ((checked_all _ rs).mp checked r mem)
    refine ⟨input _,digits,Table.entries _,?_⟩
    intro w
    have nsOK : ns.select w = required l w := of_decide_eq_true (every labelsOK w)
    rw [selected,digits,nsOK]
    have derived := add l w r.1 (sp w)
    exact ⟨rfl,derived,derived ▸ observed l.locale .speed w r.1 (sp w)⟩

end JsProof.Test262.IntlSpeedSpacing
