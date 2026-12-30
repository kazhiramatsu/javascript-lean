import Test262IntlDateErrorsConversion
import Test262IntlBrandRealm

/-!
The parts method checks its own receiver and then uses the unary
date conversion. The same receiver and the post-exception heap are
passed to the following protected call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateErrors
open Values Objects


open IntlRangeErrors (Setup Term Failure)
open IntlRangeErrors.Scene (V Store Clock Stable rangeId)

structure Trial where
  arg : Term
  error : Failure
  deriving Repr, Lean.ToExpr

def standard := Setup.parts
def site : IntlBrand.Site := ⟨"DateTimeFormat","formatToParts",false,false⟩

def Trial.ok (t : Trial) := decide (expect t.arg = some t.error)
def response (clock : Clock) (h : Store) (arg : Term) {A : Type}
    (k : Intl.DateInput.Next Unit A) :=
  Intl.DateInput.run standard.slots (.object standard.receiver)
    (IntlRangeErrors.Scene.ops clock) rangeId (.ofInt clock.milliseconds)
    (arg.value clock 0) h k

theorem active (clock : Clock) (h : Store) (arg : Term) {A : Type}
    (k : Intl.DateInput.Next Unit A) :
    response clock h arg k = outcome clock h arg k :=
  Intl.DateInput.ready (i:=standard.receiver) (slots:=standard.slots) standard.prepared.brand ..

structure Actual (clock : Clock) (h : Store) (t : Trial) : Prop where
  failure : Caught clock h t.arg t.error
  entry : ∀ (A : Type) (k : Intl.DateInput.Next Unit A),
    response clock h t.arg k = some (output h A t.error)
  final : ∀ A, (output h A t.error).2 = t.error.after h
  unique : ∀ e, Caught clock h t.arg e → t.error = e

theorem actual {h : Store} (clock : Clock) (live : Stable h)
    {t : Trial} (ok : t.ok = true) : Actual clock h t := by
  have exact : Caught clock h t.arg t.error := fun _ k =>
    before clock live (of_decide_eq_true ok) k
  exact ⟨exact,fun _ k => (active clock h _ k).trans (exact _ k),
    output_heap _ _,fun _ => distinct exact⟩

inductive Sequence (clock : Clock) : Store → List Trial → Store → Prop where
  | done : Sequence clock h [] h
  | caught : Actual clock h t → Sequence clock (t.error.after h) ts u →
      Sequence clock h (t::ts) u

theorem parts {h : Store} (clock : Clock) (stable : Stable h)
    {ts : List Trial} (ok : ts.all Trial.ok = true) :
    ∃ t, Sequence clock h ts t ∧ Stable t := by
  induction ts generalizing h with
  | nil => exact ⟨h,.done,stable⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,ran,final⟩ := ih (x.error.stable stable) ok.2
    exact ⟨t,.caught (actual clock stable ok.1) ran,final⟩
end JsProof.Test262.IntlDateErrors
