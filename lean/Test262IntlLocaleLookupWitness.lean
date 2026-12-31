import Test262IntlLocaleLookupCases

/-!
A single realizable abstract data instance for all seven paths.
The witness uses only the shape of a prefix, independent of the source
expectations. Its purpose is to rule out vacuous data implications.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLookup
open Values Objects


open Intl.LocaleLookup
open Intl.Options (ascii)

def sampleRow : Row where
  raw := root
  sorted := root
  permutation := .refl _
  ordered := root_order
  small := by decide
  reserved := by
    intro x h
    rw [root,List.mem_cons,List.mem_singleton] at h
    rcases h with h|h <;> rw [h] <;> decide

def available (s : String) := decide ((bytes s).length = 2)
def matchesLocale : Match :=
  ⟨available,fun s => if available s then some s else none⟩
def sample : Data := ⟨matchesLocale,matchesLocale,"en",fun _ => sampleRow, fun _ => ascii "latn"⟩

def missing (r : Request) := r.prefixes.all (fun t => !matchesLocale.available t)

theorem miss {r} (ok : missing r = true) : PrefixMiss matchesLocale r := by
  rw [missing,checked_all] at ok
  exact fun _ h => (Bool.not_eq_true' _).mp (ok _ h)

def consistent (r : Request) : Subject → Bool
  | .coRoot | .undRoot | .nuMiss | .lookup => missing r
  | .best => missing r && decide (matchesLocale.best r.base.name = none)
  | .resolve => decide (r.keyword = .absent) && decide (r.base.language ≠ "und") &&
      matchesLocale.available r.base.name && decide (matchesLocale.lookup r = some r.base.name) &&
      decide (matchesLocale.best r.base.name = some r.base.name)
  | _ => true

theorem possible {r s} (ok : consistent r s = true) : Assumptions sample r s := by
  cases s <;> dsimp only [consistent,Assumptions] at ok ⊢
  case coRoot => exact ⟨miss ok,fun _ => rfl⟩
  case undRoot => exact miss ok
  case nuMiss => exact miss ok
  case lookup => exact miss ok
  case best =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨miss ok.1,ok.2⟩
  case resolve =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
    refine ⟨⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2,?_⟩,fun h => by cases h⟩
    intro x h
    change x ∈ root at h
    rw [root,List.mem_cons,List.mem_singleton] at h
    rcases h with h|h <;> rw [h] <;> rfl
  all_goals exact True.intro

def verify (kind : Scope) (p : Program) :=
  decide (p.scope = kind) && p.tests.all (fun t =>
    t.input.spelling.accepted && permitted t.input t.site && consistent t.input t.site)

structure Passed (kind : Scope) (p : Program) : Prop where
  category : p.scope = kind
  initialized : ∀ t ∈ p.tests, ∀ (S : Type) proto (h : Heap S),
    Intl.LocaleDirection.Prepared t.input.spelling proto h
  inhabited : ∀ t ∈ p.tests, Assumptions sample t.input t.site
  results : ∀ d, (∀ t ∈ p.tests, Assumptions d t.input t.site) →
    ∀ e, ∀ t ∈ p.tests, RowChecks d t.input e t.site ∧
      ArrayResult (d.co t.input e) ∧ ArrayResult (d.nu t.input)

theorem verified {k p} (ok : verify k p = true) : Passed k p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,checked_all] at ok
  have active := ok.2
  refine ⟨ok.1,?_,?_,?_⟩
  · intro t hit S proto h
    have good := active t hit
    rw [Bool.and_eq_true,Bool.and_eq_true] at good
    exact Intl.LocaleDirection.prepared good.1.1 _ _
  · intro t hit
    have good := active t hit
    rw [Bool.and_eq_true] at good
    exact possible good.2
  · intro d data e t hit
    have good := active t hit
    rw [Bool.and_eq_true,Bool.and_eq_true] at good
    refine ⟨successful d good.1.2 (data t hit) e,(sorted d t.input e).1,array_result ?_⟩
    rw [numbers]; decide

end JsProof.Test262.IntlLocaleLookup
