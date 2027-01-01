import FlowLinear

/-!
A depth-first traversal. A handler emits zero or more new obligations,
which are visited in order before the old tail. Finite derivations
correspond to traces at some depth. Additional depth is harmless.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.WorkStack
open Linear (Code expansion machine)

variable {S A : Type}

def walk (step : A → Code S (List A)) : Nat → List A → Code S Unit
  | 0,_ => .blocked "incomplete traversal"
  | _+1,[] => .done ()
  | n+1,a::rest => (step a).bind fun new => walk step n (new ++ rest)

def Trace (step : A → Code S (List A)) (s : S) (tasks : List A) (t : S) :=
  ∃ n, VM.Trace expansion (VM.start (walk step n tasks) s) (VM.start (.done ()) t)

variable {step : A → Code S (List A)} {s t u : S} {n k : Nat}
  {a : A} {tasks tail : List A}

theorem more (ok : Runs machine (walk step n tasks) s () t) (le : n ≤ k) :
    Runs machine (walk step k tasks) s () t := by
  induction n generalizing s tasks k with
  | zero => cases ok
  | succ n ih =>
    cases k with
    | zero => cases le
    | succ k =>
      cases tasks with
      | nil => exact ok
      | cons a rest =>
        obtain ⟨new,mid,first,later⟩ := Runs.bind_iff.mp ok
        exact Runs.bind_iff.mpr ⟨new,mid,first,ih later (Nat.le_of_succ_le_succ le)⟩

theorem nil_iff : Trace step s [] t ↔ s = t := by
  constructor
  · rintro ⟨n,trace⟩
    have run := VM.execution_iff.mp trace
    cases n
    · cases run
    · exact (Runs.done_iff.mp run).2
  · rintro rfl
    exact ⟨1,VM.execution_iff.mpr .done⟩

theorem cons_iff : Trace step s (a::tasks) t ↔
    ∃ new mid, Runs machine (step a) s new mid ∧ Trace step mid (new ++ tasks) t := by
  constructor
  · rintro ⟨n,trace⟩
    have run := VM.execution_iff.mp trace
    cases n with
    | zero => cases run
    | succ n =>
      obtain ⟨new,mid,first,later⟩ := Runs.bind_iff.mp run
      exact ⟨new,mid,first,n,VM.execution_iff.mpr later⟩
  · rintro ⟨new,mid,first,n,later⟩
    exact ⟨n+1,VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨new,mid,first,VM.execution_iff.mp later⟩)⟩

theorem unique (x : Trace step s tasks t) (y : Trace step s tasks u) : t = u := by
  obtain ⟨m,left⟩ := x
  obtain ⟨n,right⟩ := y
  have a := more (VM.execution_iff.mp left) (Nat.le_max_left m n)
  have b := more (VM.execution_iff.mp right) (Nat.le_max_right m n)
  exact congrArg Prod.snd (Option.some.inj ((Linear.runs_iff.mp a).symm.trans (Linear.runs_iff.mp b)))

theorem append : Trace step s (tasks ++ tail) t ↔
    ∃ mid, Trace step s tasks mid ∧ Trace step mid tail t := by
  constructor
  · rintro ⟨n,trace⟩
    induction n generalizing tasks s with
    | zero => cases VM.execution_iff.mp trace
    | succ n ih =>
      cases tasks with
      | nil => exact ⟨s,nil_iff.mpr rfl,n+1,trace⟩
      | cons a rest =>
        obtain ⟨new,z,first,later⟩ := Runs.bind_iff.mp (VM.execution_iff.mp trace)
        change Runs machine (walk step n (new ++ (rest ++ tail))) z () t at later
        rw [← List.append_assoc] at later
        obtain ⟨mid,left,right⟩ := ih (VM.execution_iff.mpr later)
        exact ⟨mid,cons_iff.mpr ⟨new,z,first,left⟩,right⟩
  · rintro ⟨mid,⟨n,trace⟩,right⟩
    induction n generalizing tasks s with
    | zero => cases VM.execution_iff.mp trace
    | succ n ih =>
      cases tasks with
      | nil =>
        cases nil_iff.mp (show Trace step s [] mid from ⟨n+1,trace⟩)
        exact right
      | cons a rest =>
        obtain ⟨new,z,first,later⟩ := Runs.bind_iff.mp (VM.execution_iff.mp trace)
        refine cons_iff.mpr ⟨new,z,first,?_⟩
        change Trace step z (new ++ (rest ++ tail)) t
        rw [← List.append_assoc]
        exact ih (VM.execution_iff.mpr later)

end JsProof.Flow.WorkStack
