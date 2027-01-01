import FlowLinear

/-! Repeat a stateful command until it produces a result. A blocked
step is separate from a successful step without a result. Each path
counts the terminal test, even when the input queue starts empty. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Until

variable {S A : Type}

def loop (step : Code S (Option A)) : Nat → Code S A
  | 0 => .blocked "no terminal step"
  | n+1 => step.bind fun
    | none => loop step n
    | some a => .done a

inductive Path (step : Code S (Option A)) : S → Nat → A → S → Prop where
  | stop {s a t} : effect step s = some (some a,t) → Path step s 1 a t
  | next {s u n a t} : effect step s = some (none,u) → Path step u n a t →
      Path step s (n+1) a t

def Trace (step : Code S (Option A)) (s : S) (a : A) (t : S) :=
  ∃ fuel, VM.Trace expansion (VM.start (loop step fuel) s) (VM.start (.done a) t)

variable {step : Code S (Option A)} {s t u : S} {a b : A} {n k fuel : Nat}

theorem Path.complete (h : Path step s n a t) (ok : n ≤ fuel) :
    effect (loop step fuel) s = some (a,t) := by
  induction h generalizing fuel with
  | stop hit =>
    cases fuel with
    | zero => cases ok
    | succ => rw [loop,sequence,hit]; rfl
  | next hit _ ih =>
    cases fuel with
    | zero => cases ok
    | succ => rw [loop,sequence,hit]; exact ih (Nat.le_of_succ_le_succ ok)

theorem bounded :
    effect (loop step fuel) s = some (a,t) ↔ ∃ n, Path step s n a t ∧ n ≤ fuel := by
  refine ⟨?_,fun ⟨_,path,le⟩ => path.complete le⟩
  induction fuel generalizing s with
  | zero => intro h; cases h
  | succ m ih =>
    rw [loop,sequence]
    cases eq : effect step s with
    | none => intro h; cases h
    | some result =>
      rcases result with ⟨_|v,u⟩
      · intro h
        obtain ⟨n,path,le⟩ := ih h
        exact ⟨n+1,.next eq path,Nat.succ_le_succ le⟩
      · intro h; cases h; exact ⟨1,.stop eq,Nat.succ_le_succ (Nat.zero_le _)⟩

theorem trace_iff : Trace step s a t ↔ ∃ n, Path step s n a t := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨n,h,_⟩ := bounded.mp (Linear.trace_iff.mp run)
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨n,Linear.trace_iff.mpr (h.complete (Nat.le_refl _))⟩

theorem Path.unique (left : Path step s n a t) (right : Path step s k b u) :
    n = k ∧ a = b ∧ t = u := by
  induction left generalizing k with
  | stop hit =>
    cases right with
    | stop other =>
      cases Option.some.inj (hit.symm.trans other)
      exact ⟨rfl,rfl,rfl⟩
    | next other => cases Option.some.inj (hit.symm.trans other)
  | next hit _ ih =>
    cases right with
    | stop other => cases Option.some.inj (hit.symm.trans other)
    | next other rest =>
      cases Option.some.inj (hit.symm.trans other)
      obtain ⟨rfl,eq⟩ := ih rest
      exact ⟨rfl,eq⟩

theorem Path.cost (h : Path step s n a t) (fuel : Nat) :
    effect (loop step fuel) s = some (a,t) ↔ n ≤ fuel := by
  refine ⟨?_,h.complete⟩
  intro run
  obtain ⟨_,p,le⟩ := bounded.mp run
  rw [(h.unique p).1]; exact le

end JsProof.Flow.Linear.Until
