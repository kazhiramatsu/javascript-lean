import ObjectTemporalCivilLimit

/-!
The rejecting path needs a concrete day overflow or a missing leap
month. The normal path constructs a new ISO value and checks the
round trip. This relation contains no expected assertion values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Civil


inductive Answer where
  | normal (v : DateValue)
  | rangeError

def Fields.regulate (f : Fields) (s : System) (k : CalendarYear.Kind) (reject : Bool) : Option Answer :=
  match f.select s k with
  | none => none
  | some x =>
    if reject && x.overflows then some .rangeError
    else ((x.adjust f k).build s k).map .normal

def Update.apply (edit : Update) (v : DateValue) (s : System) (k : CalendarYear.Kind)
    (reject : Bool) : Option Answer :=
  if (edit.fields.prepare s.eras k).supplied && !(edit.merged v s k).incomplete s.eras k then
    (edit.merged v s k).regulate s k reject
  else none

inductive Regulated (f : Fields) (s : System) (k : CalendarYear.Kind) : Bool → Answer → Prop where
  | rejected {x} (choice : Selected f s k x)
      (reason : (x.plan.ordinal x.requested = none ∧ s.common x.requested = some x.chosen) ∨
        x.width < x.day) :
      Regulated f s k true .rangeError
  | returned {x reject out} (choice : Selected f s k x)
      (exactInput : reject = true → x.requested = x.chosen ∧ x.day ≤ x.width)
      (built : Resolved (x.adjust f k) s k out) :
      Regulated f s k reject (.normal out)

theorem regulate {f : Fields} {s : System} {k : CalendarYear.Kind} {b : Bool} {a : Answer}
    (ok : f.regulate s k b = some a) : Regulated f s k b a := by
  unfold Fields.regulate at ok
  cases hs : f.select s k with
  | none => rw [hs] at ok; contradiction
  | some x =>
    have sel := selected hs
    simp only [hs] at ok
    split at ok
    · next bad =>
      obtain ⟨enabled,over⟩ := Bool.and_eq_true_iff.mp bad
      cases ok
      rw [enabled]
      apply Regulated.rejected sel
      exact (Selection.tooLarge over).elim (fun h => .inl (sel.missing h)) Or.inr
    · next pass =>
      cases h : (x.adjust f k).build s k with
      | none => rw [h] at ok; contradiction
      | some out =>
        rw [h] at ok
        cases ok
        refine .returned sel ?_ (resolve h)
        intro enabled
        cases e : x.overflows with
        | false => exact Selection.inBounds e
        | true => exact False.elim (pass (Bool.and_eq_true_iff.mpr ⟨enabled,e⟩))

structure Applied (edit : Update) (v : DateValue) (s : System) (k : CalendarYear.Kind)
    (reject : Bool) (a : Answer) : Prop where
  supplied : (edit.fields.prepare s.eras k).supplied
  complete : (edit.merged v s k).incomplete s.eras k = false
  outcome : Regulated (edit.merged v s k) s k reject a

theorem applied {u : Update} {v : DateValue} {s : System} {k : CalendarYear.Kind}
    {b : Bool} {a : Answer} (h : u.apply v s k b = some a) : Applied u v s k b a := by
  unfold Update.apply at h
  split at h
  · next ok =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨yes,Bool.not_eq_true' _ |>.mp no,regulate h⟩
  · contradiction

end JsProof.Objects.Temporal.Civil
