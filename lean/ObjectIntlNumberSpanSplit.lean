import ObjectIntlNumberSpanTemplate

/-!
Recover each displayed numeral from the collapsed range. The
separator's leading code unit cannot occur in a rounded first
numeral. Currency symbols and signed prefixes are fixed per plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberSpan
open Values (Text)
open Sign (Parts)

theorem reverseRight {a b z : Text} (eq : a ++ z = b ++ z) : a = b := by
  have same := congrArg List.reverse eq
  rw [List.reverse_append,List.reverse_append] at same
  have recovered := congrArg List.reverse (List.append_cancel_left same)
  rw [List.reverse_reverse,List.reverse_reverse] at recovered
  exact recovered

def excludes (k : Nat) (a : Text) := a.all fun x => decide (x ≠ k)

theorem cut {k : Nat} {a c : Text} (aa : excludes k a = true)
    (cc : excludes k c = true) {b d : Text} (eq : a ++ k::b = c ++ k::d) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons x xs =>
      rw [excludes,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at cc
      exact False.elim (cc.1 (List.cons.inj eq).1.symm)
  | cons y ys ih =>
    rw [excludes,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at aa
    cases c with
    | nil => exact False.elim (aa.1 (List.cons.inj eq).1)
    | cons x xs =>
      rw [excludes,List.all_cons,Bool.and_eq_true] at cc
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨items,last⟩ := ih aa.2 cc.2 tail
      rw [head,items]
      exact ⟨rfl,last⟩

theorem marked (o : Origin) (ps : Parts) : render (mark o ps) = numeralText ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.2 ++ render (mark o ps) = p.2 ++ numeralText ps
    rw [ih]

theorem join (a b : List Item) : render (a ++ b) = render a ++ render b :=
  List.flatMap_append

def middle (l : Site) (p : Plan) :=
  rest l p ++ numeralText (if closeLead l p then [] else lead l p)

theorem formatPair (l : Site) (p : Plan) (a b : Parts) :
    render (pair true l p a b) =
      numeralText (lead l p) ++ (numeralText a ++
        first l p :: (middle l p ++ (numeralText b ++ numeralText (trail l p)))) := by
  unfold pair
  rw [join,join,join,join,join,join,marked,marked,marked,marked,marked,marked]
  cases l <;> cases p <;> simp only [List.append_assoc] <;> rfl

theorem recover {l p} {a b c d : Parts}
    (aa : excludes (first l p) (numeralText a) = true)
    (cc : excludes (first l p) (numeralText c) = true)
    (eq : render (pair true l p a b) = render (pair true l p c d)) :
    numeralText a = numeralText c ∧ numeralText b = numeralText d := by
  rw [formatPair,formatPair] at eq
  obtain ⟨left,tail⟩ := cut aa cc (List.append_cancel_left eq)
  exact ⟨left,reverseRight (List.append_cancel_left tail)⟩

end JsProof.Objects.Intl.NumberSpan
