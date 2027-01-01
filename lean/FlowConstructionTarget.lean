import FlowConstructionRun
import FlowSharing

/-! The new.target slot is lexical for arrows and is shadowed by an
ordinary call. Capturing writable variables cannot change its value. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Construction
open Env

def view : Option Cell → Option Val
  | none => some .undef
  | some ⟨_,.direct v,false⟩ => some v
  | _ => none

def target (frames : List Frame) : Option Val := view (find "new.target" frames)

theorem target_frame (v : Val) (fs : List Frame) : target (targetFrame v :: fs) = some v := rfl

theorem target_params {ps : List String} (clean : "new.target" ∉ ps) (args : List Val)
    (fs : List Frame) : target (params ps args :: fs) = target fs := by
  induction ps generalizing args with
  | nil => rfl
  | cons x xs ih =>
    have diff : (x == "new.target") = false := by
      apply decide_eq_false
      intro eq
      cases eq
      exact clean (.head _)
    have ok : "new.target" ∉ xs := fun mem => clean (.tail x mem)
    cases args with
    | nil =>
      have tail := ih ok []
      unfold target at *
      rw [find] at tail
      rw [params,find,List.find?_cons]
      simp only [diff]
      exact tail
    | cons a as =>
      have tail := ih ok as
      unfold target at *
      rw [find] at tail
      rw [params,find,List.find?_cons]
      simp only [diff]
      exact tail

theorem target_cons (c : Cell) (f : Frame) (fs : List Frame) :
    target ((c :: f) :: fs) =
      if c.name == "new.target" then view (some c) else target (f :: fs) := by
  unfold target
  rw [find,List.find?_cons,find]
  cases (c.name == "new.target") <;> rfl

theorem share_frame (f : Frame) (vs : CellStore) (fs gs : List Frame)
    (tail : target fs = target gs) :
    target ((shareFrame f vs).1 :: fs) = target (f :: gs) := by
  induction f generalizing vs with
  | nil => exact tail
  | cons c f ih =>
    obtain ⟨x,p,w⟩ := c
    have keep (place : Place) (mutable : Bool) (us : CellStore) :
        target ((⟨x,place,mutable⟩ :: (shareFrame f us).1) :: fs) =
          target ((⟨x,place,mutable⟩ :: f) :: gs) := by
      rw [target_cons,target_cons,ih]
    cases p with
    | shared i => exact keep (.shared i) w vs
    | direct v =>
      cases w with
      | false => exact keep (.direct v) false vs
      | true =>
        change target ((⟨x,.shared vs.length,true⟩ ::
          (shareFrame f (vs ++ [some v])).1) :: fs) = _
        rw [target_cons,target_cons,ih]
        rfl

theorem share_target (fs : List Frame) (vs : CellStore) :
    target (share fs vs).1 = target fs := by
  induction fs generalizing vs with
  | nil => rfl
  | cons f fs ih => exact share_frame _ _ _ _ (ih _)

variable {s t : World} {out : Reply} {sys : Machine} {m : Module}

theorem target_iff :
    Runs sys (eval m .newTarget) s out t ↔
      ∃ v, target s.frames = some v ∧ out = .ok v ∧ t = s := by
  rw [eval,evaluate,Runs.force_value_iff,Act.newTarget,Runs.read_iff,target]
  cases found : find "new.target" s.frames with
  | none =>
    constructor
    · intro ran
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ran
      exact ⟨_,rfl,rfl,rfl⟩
    · rintro ⟨_,eq,rfl,rfl⟩
      cases eq
      exact .done
  | some c =>
    obtain ⟨x,p,w⟩ := c
    cases p <;> cases w
    · constructor
      · intro ran
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ran
        exact ⟨_,rfl,rfl,rfl⟩
      · rintro ⟨_,eq,rfl,rfl⟩
        cases eq
        exact .done
    all_goals
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad,_⟩; cases bad

theorem saved_target {ps : List String} (clean : "new.target" ∉ ps)
    (s : World) (body name args h recv) :
    target ((Closure.save s ps body name).start args h recv).frames = target s.frames :=
  (target_params clean args _).trans (share_target _ _)

theorem nested_target {ps : List String} (clean : "new.target" ∉ ps)
    (s : World) (body name args h recv) {inner : Option String}
    (separate : inner ≠ some "new.target") :
    target ((Closure.bind s inner ps body name .ordinary).start args h recv).frames = some .undef := by
  refine (target_params clean args _).trans ?_
  cases inner with
  | none => rfl
  | some x =>
    have diff : (x == "new.target") = false := decide_eq_false (fun eq => separate (by rw [eq]))
    change target ((⟨x,_,_⟩ :: []) :: _) = _
    rw [target_cons]
    dsimp only
    rw [diff]
    rfl

theorem constructed_target {ps : List String} (clean : "new.target" ∉ ps)
    (h fresh nt args fs) :
    target (start h fresh nt ps args fs).frames = some (.object nt) :=
  (target_params clean args _).trans (target_frame _ _)

end JsProof.Flow.Construction
