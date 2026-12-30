import ObjectIntlSegmentEndpoints

/-!
The zero-offset assertions hold for any nonempty input and any segmentation. For offset one, condition only on span widths of the three code-unit input. The value of the optional Boolean field is immaterial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


open Intl.SegmentWalk

def zeroFields (s : Text) := ∀ g ps, s = flatten ps → ∃ e, containing g s 0 0 ps = some e ∧
  e.index = 0 ∧ e.input = s ∧ Recorded e

theorem first {s : Text} (positive : 0 < s.length) : zeroFields s := by
  intro g ps eq
  rcases ps with _|⟨p,ps⟩
  · rw [eq] at positive
    exact (Nat.not_lt_zero _ positive).elim
  · exact ⟨_,first_found ..,rfl,rfl,recorded _⟩

def widths : Granularity → List Nat
  | .sentence => [3]
  | _ => [1,1,1]

def fixture : Text := [97,32,99]

def oneFields (s : Text) := ∀ g,
  (∃ ps, s = flatten ps ∧ ps.map (fun p => p.text.length) = widths g) ∧
  ∀ ps, s = flatten ps → ps.map (fun p => p.text.length) = widths g →
    ∃ e, containing g s 1 0 ps = some e ∧ e.input = s ∧ Recorded e ∧
      (if g = .sentence then e.index = 0 ∧ e.segment = s else e.index = 1 ∧ e.segment = [32])

private theorem separate {ps : List Piece} (g : Granularity) (eq : fixture = flatten ps)
    (sized : ps.map (fun p => p.text.length) = [1,1,1]) :
    ∃ e, containing g fixture 1 0 ps = some e ∧ e.input = fixture ∧ Recorded e ∧
      e.index = 1 ∧ e.segment = [32] := by
  rcases ps with _|⟨⟨a,as',u⟩,_|⟨⟨b,bs,v⟩,ps⟩⟩
  · cases sized
  · cases (List.cons.inj sized).2
  · cases as' with
    | cons => cases sized
    | nil =>
      cases bs with
      | cons => cases sized
      | nil =>
        change 97::32::[99] = a :: b :: flatten ps at eq
        have h := (List.cons.inj (List.cons.inj eq).2).1
        subst b
        exact ⟨make g fixture 1 ⟨32,[],v⟩,rfl,rfl,recorded _,rfl,rfl⟩

theorem second : oneFields fixture := by
  intro g
  by_cases h : g = .sentence
  · subst g
    refine ⟨⟨[⟨97,[32,99],false⟩],rfl,rfl⟩,?_⟩
    intro ps eq ws
    have n : ps.length = 1 := by
      have l := congrArg List.length ws
      rw [List.length_map] at l
      exact l
    obtain ⟨e,look,a,b,c,d⟩ := single .sentence _ _ n eq 1 (by decide)
    exact ⟨e,look,c,d,a,b⟩
  · have sizes : widths g = [1,1,1] := by cases g <;> first | rfl | contradiction
    rw [sizes]
    refine ⟨⟨[⟨97,[],false⟩,⟨32,[],false⟩,⟨99,[],false⟩],rfl,rfl⟩,?_⟩
    intro ps eq ws
    obtain ⟨e,look,a,b,c⟩ := separate g eq ws
    exact ⟨e,look,a,b,(ite_eq_right h).symm ▸ c⟩

end JsProof.Test262.IntlSegmentOffset
