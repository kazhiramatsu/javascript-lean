import ObjectIntlCatalogProbe

/-!
ECMA-402 (2026), §§10.1 and 10.2. The default usage selects the
sort data. The first co value is null and yields "default". For the
recognized canonical options an explicit match overrides null. The
data assumption quantifies over the combined locale sample, and does
not require any one locale to offer every collation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Table
open Values (Text)
open Options (ascii field)
open Options.Record (result string)

def locales := ["en","ar","de","es","hi","ko","ln","si","sv","zh"].map ascii

structure SortData where
  matched : Text → Text
  offers : Text → Text → Bool
  noStandard : ∀ l, offers l (ascii "standard") = false
  noSearch : ∀ l, offers l (ascii "search") = false

def Eligible (x : Text) := inType x = true ∧ x ≠ ascii "default"

def co (d : SortData) (l x : Text) :=
  if d.offers (d.matched l) x then some x else none

def resolved (d : SortData) (l x : Text) := (co d l x).getD (ascii "default")

def selectedBy (d : SortData) (l x : Text) :=
  result (d.matched l) [("collation",resolved d l x)]

def ReadCo (d : SortData) (l x : Text) :=
  ∀ h : Heap Unit, ∀ call, let (i,t) := h.allocate (selectedBy d l x)
    Get call t i (field "collation") (.object i) 1 (.normal (string (resolved d l x)),t)

theorem readCo (d : SortData) (l x : Text) : ReadCo d l x := by
  intro h call
  have own : (selectedBy d l x).own (field "collation") =
      some (.fresh (string (resolved d l x))) := by
    rw [selectedBy,Options.Record.independent _ _ _ (by decide)]
    rfl
  exact ⟨_,.own (Heap.node_allocate h (selectedBy d l x)) own,.data⟩

inductive Tried (d : SortData) (x : Text) : List Text → Bool → List Text → Prop where
  | endOf : Tried d x [] false []
  | found : ReadCo d l x → resolved d l x = x → Tried d x (l::ls) true [l]
  | advance : ReadCo d l x → resolved d l x ≠ x → Tried d x ls r seen →
      Tried d x (l::ls) r (l::seen)

def Offers (d : SortData) (ls : List Text) (x : Text) :=
  ∃ l ∈ ls, d.offers (d.matched l) x = true

theorem tryAll (d : SortData) (ls : List Text) (x : Text) (ok : Eligible x) :
    ∃ r seen, Tried d x ls r seen ∧ (r = true ↔ Offers d ls x) := by
  induction ls with
  | nil =>
    exact ⟨false,[],.endOf,(fun h => by cases h),(fun ⟨_,h,_⟩ => by cases h)⟩
  | cons l rest ih =>
    cases h : d.offers (d.matched l) x with
    | true =>
      refine ⟨true,[l],.found (readCo d _ _) ?_,fun _ => ⟨l,.head _,h⟩,fun _ => rfl⟩
      rw [resolved,co,ite_eq_left h]
      rfl
    | false =>
      obtain ⟨r,seen,tail,iff⟩ := ih
      have miss : resolved d l x ≠ x := by
        rw [resolved,co,ite_eq_right (Bool.eq_false_iff.mp h)]
        exact Ne.symm ok.2
      refine ⟨_,_,.advance (readCo d l x) miss tail,?_,?_⟩
      · intro yes
        obtain ⟨y,hit,offered⟩ := iff.mp yes
        exact ⟨y,.tail _ hit,offered⟩
      · rintro ⟨y,hit,offered⟩
        apply iff.mpr
        cases hit with
        | head => rw [h] at offered; cases offered
        | tail _ rest => exact ⟨_,rest,offered⟩

theorem Tried.unique {d x ls r seen t rest}
    (h : Tried d x ls r seen) (other : Tried d x ls t rest) : r = t ∧ seen = rest := by
  induction h generalizing t rest with
  | endOf => cases other; exact ⟨rfl,rfl⟩
  | found _ hit =>
    cases other with
    | found _ _ => exact ⟨rfl,rfl⟩
    | advance _ miss _ => exact False.elim (miss hit)
  | advance _ miss _ ih =>
    cases other with
    | found _ hit => exact False.elim (miss hit)
    | advance _ _ tail =>
      obtain ⟨same,seen⟩ := ih tail
      exact ⟨same,congrArg (List.cons _) seen⟩

end JsProof.Objects.Intl.Catalogue.Table
