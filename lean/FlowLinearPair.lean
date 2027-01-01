import FlowLinearPrefix

/-! Pair an ordinary linear plan with a machine that can make calls.
Left steps can neither observe the right store nor issue calls. The
right machine, including all work spawned by requests, cannot modify
the left store. Bind exposes precisely the intermediate local state. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Pair

variable {S W Q R A B : Type}

abbrev Combined (S W Q R : Type) := Plan (S × W) Q R

abbrev front : Component S Empty Empty (S × W) Q R := LinearPrefix.left
abbrev back : Component W Q R (S × W) Q R := LinearPrefix.right

def left (x : Code S A) : Combined S W Q R A := front.lift id x

def right (x : Plan W Q R A) : Combined S W Q R A := back.lift id x

abbrev expand (e : Expansion W Q R) : Expansion (S × W) Q R := LinearPrefix.expansion e

variable {e : Expansion W Q R} {s t : S} {u v : W} {a : A} {b : B}

theorem front_fits : front.Fits machine (plain (expand (S := S) e)) :=
  LinearPrefix.first e

theorem back_fits : back.Fits (plain e) (plain (expand (S := S) e)) :=
  LinearPrefix.second e

theorem left_iff {x : Code S A} :
    Runs (plain (expand e)) (left x) (s,u) a (t,v) ↔
      effect x s = some (a,t) ∧ u = v := by
  rw [left,front_fits.runs_iff,runs_iff]
  exact ⟨fun ⟨h,eq⟩ => ⟨h,congrArg Prod.snd eq⟩,fun ⟨h,eq⟩ => ⟨h,congrArg (Prod.mk t) eq⟩⟩

theorem right_iff {x : Plan W Q R A} :
    Runs (plain (expand e)) (right x) (s,u) a (t,v) ↔
      Runs (plain e) x u a v ∧ s = t := by
  rw [right,back_fits.runs_iff]
  exact ⟨fun ⟨h,eq⟩ => ⟨h,congrArg Prod.fst eq⟩,fun ⟨h,eq⟩ => ⟨h,congrArg (·,v) eq⟩⟩

theorem left_then {x : Code S A} {k : A → Combined S W Q R B} :
    Runs (plain (expand e)) ((left x).bind k) (s,u) b (t,v) ↔
      ∃ y m, effect x s = some (y,m) ∧ Runs (plain (expand e)) (k y) (m,u) b (t,v) := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨y,⟨m,w⟩,first,last⟩
    obtain ⟨hit,rfl⟩ := left_iff.mp first
    exact ⟨_,_,hit,last⟩
  · rintro ⟨y,m,hit,last⟩
    exact ⟨y,(m,u),left_iff.mpr ⟨hit,rfl⟩,last⟩

theorem right_then {x : Plan W Q R A} {k : A → Combined S W Q R B} :
    Runs (plain (expand e)) ((right x).bind k) (s,u) b (t,v) ↔
      ∃ y w, Runs (plain e) x u y w ∧ Runs (plain (expand e)) (k y) (s,w) b (t,v) := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨y,⟨m,w⟩,first,last⟩
    obtain ⟨hit,rfl⟩ := right_iff.mp first
    exact ⟨_,_,hit,last⟩
  · rintro ⟨y,w,hit,last⟩
    exact ⟨y,(s,w),right_iff.mpr ⟨hit,rfl⟩,last⟩

end JsProof.Flow.Linear.Pair
