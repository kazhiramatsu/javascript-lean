import JModelPipeline

/-!
Use the left component of the world for the current module or reaction
state. Each primitive may refuse the transition. The right component
belongs to the caller and is preserved even for a composite transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleStep
open Flow

variable {S W Q R A : Type} {sys : System (S × W) Q R}
  {p q : Plan (S × W) Q R Unit} {f g : S → Option S} {a b : S} {s t : W}

def changeState (f : S → Option S) : Plan (S × W) Q R Unit :=
  .read fun st => match f st.1 with
    | none => .blocked "unsupported module transition"
    | some next => .write (next,st.2) (.done ())

def Models (sys : System (S × W) Q R) (p : Plan (S × W) Q R Unit)
    (f : S → Option S) : Prop :=
  ∀ {a b s t}, Runs sys p (a,s) () (b,t) ↔ f a = some b ∧ s = t

theorem step : Models sys (changeState f) f := by
  intro a b s t
  rw [changeState,Runs.read_iff]
  cases h : f a with
  | none =>
    constructor
    · intro run; cases run
    · rintro ⟨bad,_⟩; cases bad
  | some next =>
    rw [Runs.write_iff,Runs.done_iff]
    constructor
    · rintro ⟨_,same⟩; cases same; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact ⟨rfl,rfl⟩

theorem idle : Models sys (.done ()) some := by
  intro a b s t
  rw [Runs.done_iff]
  constructor
  · rintro ⟨_,same⟩; cases same; exact ⟨rfl,rfl⟩
  · rintro ⟨eq,rfl⟩; cases eq; exact ⟨rfl,rfl⟩

theorem Models.next (left : Models sys p f) (right : Models sys q g) :
    Models sys (p.bind fun _ => q) (fun a => f a >>= g) := by
  intro a b s t
  rw [Runs.bind_iff]
  dsimp only
  constructor
  · rintro ⟨_,⟨i,u⟩,before,after⟩
    obtain ⟨h,rfl⟩ := left.mp before
    obtain ⟨k,rfl⟩ := right.mp after
    rw [h]
    exact ⟨k,rfl⟩
  · rintro ⟨h,rfl⟩
    cases mid : f a with
    | none => rw [mid] at h; cases h
    | some i =>
      rw [mid] at h
      exact ⟨(),(i,s),left.mpr ⟨mid,rfl⟩,right.mpr ⟨h,rfl⟩⟩

def walk (one : A → Plan (S × W) Q R Unit) : List A → Plan (S × W) Q R Unit
  | [] => .done ()
  | x :: xs => (one x).bind fun _ => walk one xs

theorem walk_iff {one : A → Plan (S × W) Q R Unit} {update : A → S → Option S}
    (each : ∀ x, Models sys (one x) (update x)) (xs : List A) :
    Models sys (walk one xs) (fun a => xs.foldlM (fun st x => update x st) a) := by
  induction xs with
  | nil => exact idle
  | cons x xs ih => exact Models.next (each x) ih

theorem walked_cons {one : A → Plan (S × W) Q R Unit} {x : A} {xs : List A} :
    Runs sys (walk one (x :: xs)) (a,s) () (b,t) ↔
      ∃ i u, Runs sys (one x) (a,s) () (i,u) ∧
        Runs sys (walk one xs) (i,u) () (b,t) := by
  rw [walk,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨i,u⟩,before,after⟩; exact ⟨i,u,before,after⟩
  · rintro ⟨i,u,before,after⟩; exact ⟨(),(i,u),before,after⟩

end JsProof.JSCert.Registered.ModuleStep
