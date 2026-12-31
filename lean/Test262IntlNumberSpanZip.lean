import Test262IntlNumberSpanLive
import ObjectIntlDurationRowLoop
import Test262IntlLanguageTagsLoop

/-!
Resume zip until the first false length comparison. Before the next
resume, destructure the yielded triple, compare both records, and
run the three property probes on the actual entry only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Classes (Store)
open Intl.NumberSpan (Item create)
open Intl.ListParts (Seen)
open Intl.Duration.Render.Rows (Triple triple)
open Assign (indexKey lengthKey)
open ArrayJoin (item)
open IntlLanguageTags (increment increases)
open IntlPluralProperties (Checked)
open ArrayCallback (indexValue)

inductive Resumes (a b : Nat) (all : List Item) :
    Store → Nat → List Item → Store → Prop where
  | done : Live h a b all all.length → Seen h a lengthKey (indexValue all.length) →
      (Number.ofNat all.length).lt (.ofNat all.length) = false →
      Resumes a b all h all.length [] h
  | step {p : Item} :
      Live h a b all k → Seen h a lengthKey (indexValue all.length) →
      (Number.ofNat k).lt (.ofNat all.length) = true →
      Seen h a (indexKey k) (.object (a+1+k)) → Seen h b (indexKey k) (.object (b+1+k)) →
      a+1+k ≠ b+1+k → Triple k (a+1+k) (b+1+k) →
      Described h (a+1+k) p → Described h (b+1+k) p →
      Checked (a+1+k) h (requests p) t →
      increment (.ofNat k) = some (.ofNat (k+1)) → Resumes a b all t (k+1) ps u →
      Resumes a b all h k (p::ps) u

variable {a b : Nat} {all : List Item}

theorem visits (small : all.length ≤ Arrays.maxLength) (h : Store) {k : Nat} (ps : List Item)
    (ok : Live h a b all k) (size : k+ps.length = all.length)
    (remaining : ∀ j p, item ps j = some p → item all (k+j) = some p) :
    ∃ u, Resumes a b all h k ps u := by
  have le : all.length ≤ 2^53 := Nat.le_trans small (by decide)
  induction ps generalizing h k with
  | nil =>
    change k = all.length at size
    subst k
    refine ⟨_,.done ok (Intl.NumberSpan.length ok.left) ?_⟩
    rw [Number.natural_lt le le,decide_eq_false (Nat.lt_irrefl _)]
  | cons p ps ih =>
    have first : item all k = some p := remaining 0 p rfl
    rw [List.length_cons,Nat.add_succ] at size
    have lt : k < all.length := by rw [← size];exact Nat.lt_succ_of_le (Nat.le_add_right ..)
    have actual := describe (ok.actual k p (Nat.le_refl _) first)
    have expected := describe (ok.expected k p first)
    obtain ⟨t,probe⟩ := probed actual
    obtain ⟨u,more⟩ := ih t (after ok lt probe) (by rw [Nat.succ_add,size])
      (fun j q hit => by rw [Nat.succ_add,← Nat.add_succ];exact remaining (j+1) q hit)
    have distinct : a+1+k < b+1+k := Nat.lt_trans (space ok lt)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..))
    refine ⟨_,.step ok (Intl.NumberSpan.length ok.left) ?_
      (Intl.NumberSpan.index ok.left small first) (Intl.NumberSpan.index ok.right small first)
      (Nat.ne_of_lt distinct) (triple ..) actual expected probe (increases (Nat.le_trans lt le)) more⟩
    rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) le) le]
    exact decide_eq_true lt

def Zipped (h : Store) (ps : List Item) (u : Store) : Prop :=
  let t := create h ps
  let v := create t ps
  let a := h.nodes.length
  let b := t.nodes.length
  Seen v a lengthKey (indexValue ps.length) ∧ Seen v b lengthKey (indexValue ps.length) ∧
    Resumes a b ps v 0 ps u

theorem zipped {ps : List Item} (small : ps.length ≤ Arrays.maxLength) (h : Store) :
    ∃ u, Zipped h ps u := by
  have ok := live h ps
  obtain ⟨u,steps⟩ := visits small _ ps ok (Nat.zero_add _) (fun _ _ hit => by rw [Nat.zero_add]; exact hit)
  exact ⟨u,Intl.NumberSpan.length ok.left,Intl.NumberSpan.length ok.right,steps⟩

end JsProof.Test262.IntlNumberSpan
