import Test262IntlDatePlainInput
import ObjectIntlDatePlainArray
import ObjectIntlDatePlainFind

/-!
Separate matcher data from the verified observation. Plain inputs pass epoch nanoseconds interpreted at offset zero. The ordinary path takes the computed UTC milliseconds and retains the zone style. A numeric matcher may insert hour-cycle periods and literals. Reserve the UTF-16 disjointness premise for text assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values Objects


open Intl.DatePlain (Entry plain regular styles Fitted Produced Marked Independent Searched)
open Intl.Options (ascii)

structure Host where
  calendars : Temporal.CalendarId.Host
  selected : Text → Text
  output : Text → Intl.DatePlain.Request → Int → Option Int → List Entry

def ordinary (data : Host) (p : Program) (style : Text) (ms : Int) :=
  data.output p.locale (regular style) (ms * 1000000) none

def rendered (data : Host) (p : Program) (q : Schedule) :=
  data.output p.locale (plain p.shape) q.left q.right

def Small (entries : List Entry) := entries ≠ [] ∧ entries.length ≤ Arrays.maxLength

def Additional (data : Host) (p : Program) (q : Schedule) : Prop :=
  match q.baseline with
  | none => True
  | some ms =>
    Independent (rendered data p q) ∧
    ∀ style ∈ p.order, Small (ordinary data p style ms) ∧ Marked (ordinary data p style ms)

structure LocaleData (data : Host) (p : Program) (q : Schedule) : Prop where
  available : data.calendars.has gregory = true
  matching : data.selected p.locale = gregory
  sized : Small (rendered data p q)
  numeric : Fitted (plain p.shape) (rendered data p q)
  text : Additional data p q

def Seen (data : Host) (p : Program) (q : Schedule) (style : Text) : Prop :=
  match q.baseline with
  | none =>
    Produced (rendered data p q) ∧
    ∀ e, e ∈ rendered data p q → e.key.text ≠ ascii "timeZoneName"
  | some ms =>
    Produced (ordinary data p style ms) ∧
    Searched (ordinary data p style ms) (rendered data p q)

structure IterationResult (data : Host) (p : Program) (q : Schedule) (style : Text) : Prop where
  valid : Intl.DateConflict.Field.zone.rule.Valid style
  request : Intl.DatePlain.get p.shape false (Intl.DatePlain.onlyZone style) =
    some (plain p.shape)
  ordinary : Intl.DatePlain.get .date true (Intl.DatePlain.onlyZone style) =
    some (regular style)
  nonempty : rendered data p q ≠ []
  result : Seen data p q style

theorem perStyle {data p q style} (env : LocaleData data p q) (row : style ∈ p.order)
    (member : style ∈ styles) : IterationResult data p q style := by
  have plan := Intl.DatePlain.relevant p.shape style
  refine ⟨Intl.DatePlain.style_valid member,plan.1,plan.2,env.sized.1,?_⟩
  unfold Seen
  cases b : q.baseline with
  | none => exact ⟨Intl.DatePlain.produced env.sized.2,Intl.DatePlain.forbidden env.numeric⟩
  | some ms =>
    have extra := env.text
    unfold Additional at extra
    rw [b] at extra
    obtain ⟨safe,all⟩ := extra
    obtain ⟨small,labels⟩ := all style row
    exact ⟨Intl.DatePlain.produced small.2,Intl.DatePlain.searched labels safe⟩

end JsProof.Test262.IntlDatePlain
