import FlowResizeTypedNextRead

/-! An exhausted cursor is inspected before the view. An open cursor
at the wrong address blocks, an invalidated view reports TypeError.
For abrupt completion only the error is observed. The unchanged VM
store there carries no assumption about a later request. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedIteration
open Objects (ObjectId Heap)
open Objects.Iteration
open Objects.Iteration.Indexed (Layout Cells World Answer)
open Objects.TypedArrays (Witness)
open Linear (Code machine effect sequence fetch)
variable {S : Type} {p : Layout} {w t : World S} {wt : Witness} {cells : Cells} {i : ObjectId}

def reply (op : Code (World S) ObjectId) : Code (World S) (Objects.Completion ObjectId) :=
  op.bind fun id => .done (.normal id)

def pull (p : Layout) (wt : Witness) (cells : Cells) : Code (World S) (Objects.Completion ObjectId) :=
  .read fun w =>
    match w.cursor.source with
    | none => reply (publish p .undef true)
    | some addr =>
      if addr = wt.id then
        if wt.outOfBounds then .done .typeError else reply (live p wt cells)
      else .blocked "foreign iterator source"

def packed (w : World S) : Objects.Completion (Answer S) → Objects.Completion ObjectId × World S
  | .normal (j,t) => (.normal j,t)
  | .typeError => (.typeError,w)
  | .throwValue x => (.throwValue x,w)

theorem pull_eq (p wt cells) (w : World S) :
    effect (pull p wt cells) w = (Indexed.viewNext p wt cells w).map (packed w) := by
  rw [pull,effect,Indexed.viewNext]
  cases src : w.cursor.source with
  | none =>
    dsimp only
    rw [reply,sequence,publish_eq]
    rfl
  | some addr =>
    dsimp only
    by_cases ok : addr = wt.id
    · subst addr
      rw [ite_eq_left rfl,ite_eq_left rfl]
      cases wt.outOfBounds with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,reply,sequence,live_eq src]
        cases Indexed.next (Indexed.fromView p wt cells) w <;> rfl
    · rw [ite_eq_right ok,ite_eq_right ok]; rfl

theorem pull_iff :
    Runs machine (pull p wt cells) w (.normal i) t ↔
      Indexed.viewNext p wt cells w = some (.normal (i,t)) := by
  rw [Linear.runs_iff,pull_eq]
  constructor
  · cases Indexed.viewNext p wt cells w with
    | none => exact fun bad => nomatch bad
    | some out =>
      cases out with
      | normal pair => obtain ⟨j,u⟩ := pair; intro ok; cases ok; rfl
      | _ => exact fun bad => nomatch bad
  · intro ok; rw [ok]; rfl

theorem invalid :
    (∃ t, Runs machine (pull p wt cells) w .typeError t) ↔
      w.cursor.source = some wt.id ∧ wt.outOfBounds = true := by
  rw [← Indexed.view_error (p:=p) (cells:=cells)]
  constructor
  · rintro ⟨t,h⟩
    rw [Linear.runs_iff,pull_eq] at h
    cases eq : Indexed.viewNext p wt cells w with
    | none => rw [eq] at h; cases h
    | some result => rw [eq] at h; cases result <;> cases h; rfl
  · intro h
    refine ⟨w,Linear.runs_iff.mpr ?_⟩
    rw [pull_eq,h]
    rfl

theorem completed (closed : w.cursor.source = none) :
    Runs machine (pull p wt cells) w (.normal i) t ↔
      Indexed.finish p w = (i,t) := by
  rw [pull_iff,Indexed.view_closed closed,Option.some.injEq,Objects.Completion.normal.injEq]

end JsProof.Flow.TypedIteration
