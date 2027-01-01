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

def slot (key : String) (frames : List Frame) : Option Val := view (find key frames)

variable {key : String}

theorem slot_params {ps : List String} (clean : key ∉ ps) (args : List Val)
    (fs : List Frame) : slot key (params ps args :: fs) = slot key fs := by
  induction ps generalizing args with
  | nil => rfl
  | cons x xs ih =>
    have diff : (x == key) = false := by
      apply decide_eq_false
      intro eq
      cases eq
      exact clean (.head _)
    have ok : key ∉ xs := fun mem => clean (.tail x mem)
    cases args with
    | nil =>
      have tail := ih ok []
      unfold slot at *
      rw [find] at tail
      rw [params,find,List.find?_cons]
      simp only [diff]
      exact tail
    | cons a as =>
      have tail := ih ok as
      unfold slot at *
      rw [find] at tail
      rw [params,find,List.find?_cons]
      simp only [diff]
      exact tail

theorem slot_cons (c : Cell) (f : Frame) (fs : List Frame) :
    slot key ((c :: f) :: fs) =
      if c.name == key then view (some c) else slot key (f :: fs) := by
  unfold slot
  rw [find,List.find?_cons,find]
  cases (c.name == key) <;> rfl

theorem share_frame (f : Frame) (vs : CellStore) (fs gs : List Frame)
    (tail : slot key fs = slot key gs) :
    slot key ((shareFrame f vs).1 :: fs) = slot key (f :: gs) := by
  induction f generalizing vs with
  | nil => exact tail
  | cons c f ih =>
    obtain ⟨x,p,w⟩ := c
    have keep (place : Place) (mutable : Bool) (us : CellStore) :
        slot key ((⟨x,place,mutable⟩ :: (shareFrame f us).1) :: fs) =
          slot key ((⟨x,place,mutable⟩ :: f) :: gs) := by
      rw [slot_cons,slot_cons,ih]
    cases p with
    | shared i => exact keep (.shared i) w vs
    | direct v =>
      cases w with
      | false => exact keep (.direct v) false vs
      | true =>
        change slot key ((⟨x,.shared vs.length,true⟩ ::
          (shareFrame f (vs ++ [some v])).1) :: fs) = _
        rw [slot_cons,slot_cons,ih]
        rfl

theorem share_slot (fs : List Frame) (vs : CellStore) :
    slot key (share fs vs).1 = slot key fs := by
  induction fs generalizing vs with
  | nil => rfl
  | cons f fs ih => exact share_frame _ _ _ _ (ih _)

def target (frames : List Frame) : Option Val := slot "new.target" frames

theorem target_frame (v : Val) (fs : List Frame) : target (targetFrame v :: fs) = some v := rfl

theorem target_params {ps : List String} (clean : "new.target" ∉ ps) (args : List Val)
    (fs : List Frame) : target (params ps args :: fs) = target fs :=
  slot_params clean args fs

theorem target_cons (c : Cell) (f : Frame) (fs : List Frame) :
    target ((c :: f) :: fs) =
      if c.name == "new.target" then view (some c) else target (f :: fs) :=
  slot_cons c f fs

theorem share_target (fs : List Frame) (vs : CellStore) :
    target (share fs vs).1 = target fs := share_slot _ _

variable {s t : World} {out : Reply} {sys : Machine} {m : Module}

theorem target_iff :
    Runs sys (eval m .newTarget) s out t ↔
      ∃ v, target s.frames = some v ∧ out = .ok v ∧ t = s := by
  rw [eval,evaluate,Runs.force_value_iff,Act.newTarget,Runs.read_iff,target,slot]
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
