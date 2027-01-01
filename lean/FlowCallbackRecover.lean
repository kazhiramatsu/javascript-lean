import FlowCallbackBack

/-!
Reconstruct the Test262 observation at every visited index from an actual
Flow derivation. The event list and final heap do not depend on the
operation budget used for the reconstruction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Back
open Observation (Reflects exit)
open Objects.ArrayCallback (Progress Control Event nextStep)

variable {m : Module} {s t : World} {A B : Type}
  {p : Action A} {f : A → Action B} {r : Objects.Completion B}

def following (k : A → Action B) : Objects.Completion A → Action B
  | .normal v => k v
  | .typeError => Act.stop .typeError
  | .throwValue v => Act.stop (.throwValue v)

theorem injective {u v : Objects.Completion A} (same : exit id u = exit id v) : u = v := by
  have eq := congrArg Observation.record same
  rw [Observation.record_exit,Observation.record_exit] at eq
  exact Option.some.inj eq

theorem separate (run : Runs (system m) (Act.bind p f) s (exit id r) t) :
    ∃ c : Objects.Completion A, ∃ u, Runs (system m) p s (exit id c) u ∧
      Runs (system m) (following f c) u (exit id r) t := by
  obtain ⟨a,u,left,right⟩ := Runs.bind_iff.mp run
  cases a with
  | ok x => exact ⟨.normal x,u,left,right⟩
  | error e =>
    have eq := (Runs.done_iff.mp right).1
    cases r with
    | normal => cases eq
    | typeError => cases eq; exact ⟨.typeError,u,left,right⟩
    | throwValue v => cases eq; exact ⟨.throwValue v,u,left,right⟩

theorem consume (m : Module) (s : World) (l : Loop) (pr : Progress) (k : Nat)
    (obs : Objects.Completion (Option Val)) :
    Reflects m s (l.consume pr k obs)
      (fun n h => (inflate m s n l).applySlot pr k (obs,h)) (fun _ => id) := by
  cases obs with
  | normal val =>
    cases val with
    | none => exact .pure fun _ => rfl
    | some x => exact present _ _ _ _ _ _
  | typeError => exact .typeError
  | throwValue e =>
    intro h res u ran
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
    cases res <;> cases eq
    exact ⟨rfl,0,fun _ _ => rfl⟩

theorem map_id (v : Objects.Completion A) : v.map id = v := by cases v <;> rfl

theorem tick {h : Heap} {pr : Progress} {l : Loop} {pos : Nat}
    {result : Objects.Completion Control}
    (ran : Runs (system m) (l.tick m pr (l.index pos)) {s with heap := h}
      (exit id result) t) :
    t = {s with heap := t.heap} ∧
    ∃ ev bound, ∀ n ≥ bound,
      (inflate m s n l).tick h pr pos = some ⟨ev,result,t.heap⟩ := by
  obtain ⟨obs,u,read,following⟩ := separate ran
  obtain ⟨same,a,found⟩ := probe m s l _ _ _ _ read
  have applied : Runs (system m) (l.consume pr (l.index pos) obs) {s with heap := u.heap}
      (exit id result) t := by
    rw [same] at following
    cases obs with
    | normal val => cases val <;> exact following
    | _ => exact following
  obtain ⟨state,b,step⟩ := consume m s l _ _ _ _ _ _ applied
  refine ⟨state,⟨l.index pos,obs,l.plan pr (l.index pos) obs⟩,max a b,fun n enough => ?_⟩
  have both := Nat.max_le.mp enough
  have seen := found n both.1
  have next := step n both.2
  dsimp only at seen next
  rw [map_id] at seen next
  refine Objects.ArrayCallback.tick_iff.mpr ⟨(obs,u.heap),seen,next,?_⟩
  cases obs with
  | normal val => cases val <;> rfl
  | _ => rfl

variable {h : Heap} {pr : Progress} {l : Loop} {pos count : Nat}
  {res : Objects.Completion Val} {ctrl : Objects.Completion Control}

def next (l : Loop) (m : Module) (pos count : Nat) : Control → Action Val
  | .stop v => Act.pure v
  | .more pr => l.scan m pr (pos+1) count

theorem stop {u : World} {final : Objects.Completion Val}
    (last : nextStep ctrl = .finish final)
    (ran : Runs (system m) (following (next l m pos count) ctrl) u (exit id res) t) :
    final = res ∧ u = t := by
  cases ctrl with
  | normal c =>
    cases c with
    | more => cases last
    | stop v =>
      cases last
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
      exact ⟨injective (u := .normal v) eq,rfl⟩
  | typeError =>
    cases last
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
    exact ⟨injective (u := .typeError) eq,rfl⟩
  | throwValue v =>
    cases last
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
    exact ⟨injective (u := .throwValue v) eq,rfl⟩

theorem scan (ran : Runs (system m) (l.scan m pr pos count) {s with heap := h} (exit id res) t)
    (window : pos + count = l.length) :
    t = {s with heap := t.heap} ∧
    ∃ events : List Event, ∃ bound, ∀ n ≥ bound,
      Objects.ArrayCallback.Visits (inflate m s n l) h pr pos ⟨res,t.heap,events⟩ := by
  induction count generalizing pos pr h with
  | zero =>
    have base : Runs (system m) (.done (exit id (l.finish pr))) {s with heap := h}
        (exit id res) t := by
      rw [Loop.scan_zero] at ran
      cases e : l.finish pr <;> rw [e] at ran <;> exact ran
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp base
    cases injective eq
    refine ⟨rfl,[],0,fun n _ => ?_⟩
    have endPos : ¬ pos < l.length := Nat.not_lt_of_ge (Nat.le_of_eq window.symm)
    exact .done endPos
  | succ count ih =>
    have inside : pos < l.length := by
      rw [← window]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    rw [Loop.scan_succ] at ran
    obtain ⟨c,u,first,rest⟩ := separate (f := next l m pos count) ran
    obtain ⟨same,ev,a,step⟩ := tick first
    cases transition : nextStep c with
    | finish result =>
      obtain ⟨rfl,rfl⟩ := stop transition rest
      exact ⟨same,[ev],a,fun n enough => .stop inside (step n enough) transition⟩
    | advance v =>
      have go : c = .normal (.more v) := by
        cases c with
        | normal x => cases x <;> cases transition; rfl
        | _ => cases transition
      rw [go,same] at rest
      obtain ⟨agree,events,b,tail⟩ := ih (pos := pos+1) (pr := v) (h := u.heap) rest
        (by rw [Nat.succ_add]; exact window)
      refine ⟨agree,ev :: events,max a b,fun n enough => ?_⟩
      have both := Nat.max_le.mp enough
      exact .more inside (step n both.1) transition (tail n both.2)

end JsProof.Flow.Callback.Back
