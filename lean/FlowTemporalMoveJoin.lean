import FlowTemporalMoveLink

/-!
A concrete prefix and suffix must agree on the entire frame. Store
agreement alone licenses continuation from a related frame, but does
not identify the two heaps. Replaying a staged suffix always uses the
actual frame left by its prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}
variable {pendingRows : List TemporalMove.Statement} {e f : Env}
  {w t : World S} {a b : Calendars} {target : Object}

variable {start middle final : Frame S}

theorem split_link (run : Linked strict r c start (xs ++ ys) pendingRows final) :
    ∃ cut, Linked strict r c start xs (ys ++ pendingRows) cut ∧
      Linked strict r c cut ys pendingRows final := by
  induction xs generalizing start with
  | nil => exact ⟨_,.stop (initial run),run⟩
  | cons head xs ih =>
    rw [List.cons_append] at run
    cases run with
    | next first one tail =>
      obtain ⟨cut,front,back⟩ := ih tail
      rw [List.append_assoc] at first
      exact ⟨cut,.next first one front,back⟩

theorem join_link (left : Linked strict r c start xs (ys ++ pendingRows) middle)
    (right : Linked strict r c middle ys pendingRows final) :
    Linked strict r c start (xs ++ ys) pendingRows final := by
  induction xs generalizing start with
  | nil => cases left; exact right
  | cons x xs ih =>
    cases left with
    | next before one tail =>
      rw [← List.append_assoc] at before
      exact .next before one (ih tail)

theorem linked_append :
    Linked strict r c start (xs ++ ys) pendingRows final ↔
      ∃ cut, Linked strict r c start xs (ys ++ pendingRows) cut ∧
        Linked strict r c cut ys pendingRows final :=
  ⟨split_link,fun ⟨_,front,back⟩ => join_link front back⟩

theorem resume (first : Linked strict r c start xs (ys ++ pendingRows) middle)
    (tail : Staged.Segment c middle.store ys last) :
    ∃ final, Linked strict r c middle ys pendingRows final ∧
      Linked strict r c start (xs ++ ys) pendingRows final ∧ final.store = last := by
  obtain ⟨_,back,eq⟩ := lift strict (terminal first) (segment_iff.mpr tail)
  exact ⟨_,back,join_link first back,eq⟩

theorem staged (strict : Bool) (ready : Ready r c start ((xs ++ ys) ++ pendingRows))
    (front : Staged.Segment c start.store xs mid) (back : Staged.Segment c mid ys last) :
    ∃ cut final, Linked strict r c start xs (ys ++ pendingRows) cut ∧ cut.store = mid ∧
      Linked strict r c cut ys pendingRows final ∧ final.store = last ∧
      Linked strict r c start (xs ++ ys) pendingRows final := by
  rw [List.append_assoc] at ready
  obtain ⟨cut,left,eq⟩ := lift strict ready (segment_iff.mpr front)
  subst mid
  obtain ⟨final,right,both,done⟩ := resume left back
  exact ⟨cut,final,left,rfl,right,done,both⟩

theorem prefix_environment (link : Linked strict r c start (xs ++ ys) pendingRows final) :
    ∃ cut : Frame S, Executes c start.store xs cut.store ∧ Executes c cut.store ys final.store ∧
      Extension start.world start.calendars cut.world cut.calendars ∧
      Extension cut.world cut.calendars final.world final.calendars ∧
      State r c cut.store cut.env cut.world cut.calendars ∧
      Scope cut.store cut.env (ys ++ pendingRows) := by
  obtain ⟨cut,left,right⟩ := split_link link
  exact ⟨cut,machine left,machine right,retained left,retained right,
    (terminal left).represented,(terminal left).pending⟩

end JsProof.Test262.TemporalMoveComposition
