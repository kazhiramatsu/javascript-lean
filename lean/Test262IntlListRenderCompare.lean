import Test262IntlListRenderIteration
import Test262IntlListRenderCall

/-!
Check the expected result against independently composed parts. The locale premise quantifies over contextual pattern selection, requiring only the sites reached for the given inputs. Both methods share the same composition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open Intl.StringList (Items)
open Intl.ListParts (Part Parts Select parts Readback)
open Intl.StringList.User (text)
open Objects.Strings.Iteration (split)

def check (site : Profile) (m : Method) (xs : Items) (want : Expected) :=
  decide (xs.length ≤ 8) && decide (projected m (parts site.select true xs) = want) &&
  wellFormed (Intl.ListParts.format site.select xs)

def Trial.checked (site : Profile) (m : Method) (row : Trial) :=
  row.items.all wellFormed && check site m row.items row.expected

def Observed (actual : Select) (xs : Items) (m : Method) (want : Expected) : Prop :=
  let out := parts actual true xs
  match m with
  | .format =>
    Text.Representable (Intl.ListParts.format actual xs) ∧
    want = .text (Intl.ListParts.format actual xs)
  | .parts =>
    want = .parts (out.map fun p => (p.kind,p.value)) ∧
    ∀ (h : GeneratorMeta.Store), ∃ t,
      Intl.ListParts.create 0 1 h out = some (.normal (.object h.nodes.length),t) ∧
      Readback t h.nodes.length out

def Compared (site : Profile) (m : Method) (xs : Items) (want : Expected) :=
  ∀ actual, Data site actual true xs → Observed actual xs m want

theorem compared {site m xs want} (ok : check site m xs want = true) :
    xs.length ≤ 8 ∧ Compared site m xs want := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,?_⟩
  intro actual locale
  have agree := transfer locale
  cases m with
  | format =>
    have same : Intl.ListParts.format actual xs = Intl.ListParts.format site.select xs := by
      rw [Intl.ListParts.format,agree];rfl
    refine ⟨?_,?_⟩
    · rw [same];exact represented ok.2
    · rw [same];exact ok.1.2.symm
  | parts =>
    refine ⟨?_,fun h => Intl.ListParts.readback _ _ h (Intl.ListParts.capacity _ ok.1.1)⟩
    rw [agree]
    exact ok.1.2.symm

structure Every (p : Profile) (m : Method) (t : Trial) : Prop where
  inputs : ∀ s ∈ t.items, Text.Representable s
  transforms : Transformed t.items
  observed : Compared p m t.items t.expected

theorem every {p m t} (ok : Trial.checked p m t = true) : Every p m t := by
  rw [Trial.checked,Bool.and_eq_true,Values.checked_all] at ok
  have check := compared ok.2
  exact ⟨fun _ h => represented (ok.1 _ h),transformed check.1,check.2⟩

end JsProof.Test262.IntlListRender
