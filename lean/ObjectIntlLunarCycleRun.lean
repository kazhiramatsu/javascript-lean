import ObjectIntlLunarCycleCount
import ObjectIntlLunarCycleShift

/-!
The parts assertion handles both abbreviations. If the year is elided,
the expected array moves slots 1 and 2 to positions 0 and 1, then
shrinks. If the year is present, none of those mutations occur.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCycle
open Values (Text)
open Options (ascii)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

inductive Site where
  | whole | components | counts
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Program where
  | whole (a b : Text)
  | components (values : List Item)
  | counts
  deriving Repr, Lean.ToExpr

def Program.site : Program → Site
  | .whole _ _ => .whole
  | .components _ => .components
  | .counts => .counts

def actual (full : Bool) := chinese full 2019
def expected (xs : List Item) (full : Bool) :=
  if (actual full).length ≤ 2 then xs.tail else xs

def choices (a b : Text) (full : Bool) :=
  ArraySearch.Dense.found (textValue (render (actual full))) ([a,b].map textValue)

def good : Program → Bool
  | .whole a b => choices a b true && choices a b false
  | .components xs =>
    decide (actual true = expected xs true) && decide (actual false = expected xs false)
  | .counts => true

def verify (site : Site) (p : Program) := decide (p.site = site) && good p

def Shifted : Prop :=
  (∃ n, ArrayUpdate.Executes edits start shift (.normal (.object 1),finish.2) n ∧ n ≤ 4) ∧
    claims finish.2

def Claims : Program → Prop
  | .whole a b => Fixed ∧ (∀ proto fn h, DateCapture.Shared proto fn h) ∧
      ∀ full, Listed [a,b] (render (actual full))
  | .components xs => Fixed ∧ ∀ full, Walk (actual full) ∧
      ((actual full).length ≤ 2 → Shifted) ∧ actual full = expected xs full
  | .counts => Counts

def Passed (site : Site) (p : Program) := p.site = site ∧ Claims p

theorem verified {site p} (yes : verify site p = true) : Passed site p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at yes
  refine ⟨yes.1,?_⟩
  have ok := yes.2
  cases p with
  | whole a b =>
    rw [good,Bool.and_eq_true] at ok
    refine ⟨fixed,DateCapture.shared,fun full => listed (by change 2 ≤ Arrays.maxLength;decide) ?_⟩
    cases full
    · exact ok.2
    · exact ok.1
  | components xs =>
    rw [good,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    refine ⟨fixed,fun full => ⟨walk ?_,fun _ => shifted,?_⟩⟩
    · cases full <;> decide
    · cases full
      · exact ok.2
      · exact ok.1
  | counts => exact counts

end JsProof.Objects.Intl.LunarCycle
