import FlowClassInspectThen

/-! Some reference instructions expose the answer but discard the
    final state. Existential projection leaves the complete state in
    the VM derivation and never reinstates an earlier state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Query

variable {W A B : Type} {h : W} {x : Code W A} {f : Option A}

def Observes (s : W) (cmd : Code W A) (out : Option A) :=
  (effect cmd s).map Prod.fst = out

theorem Reads.observes (read : Reads h x f) : Observes h x f := by
  rw [Observes,read]
  cases f <;> rfl

theorem Observes.exists_run {a} (ok : Observes h x f) :
    (∃ t, Runs machine x h a t) ↔ f = some a := by
  rw [← ok]
  constructor
  · rintro ⟨t,ran⟩
    rw [runs_iff.mp ran]; rfl
  · cases effectRun : effect x h with
    | none => exact fun h => nomatch h
    | some pair =>
      rcases pair with ⟨v,t⟩
      intro eq
      cases eq
      exact ⟨_,runs_iff.mpr effectRun⟩

theorem Observes.take {v : Option B} {k : B → Code W A} {g : B → Option A}
    (next : ∀ b, Observes h (k b) (g b)) :
    Observes h (fetch v k) (v >>= g) := by
  cases v with
  | none => rfl
  | some b => exact next b

theorem Observes.after {cmd : Code W B} {v : Option (B × W)} {k : B → Code W A}
    {g : B × W → Option A} (first : effect cmd h = v)
    (next : ∀ b t, Observes t (k b) (g (b,t))) :
    Observes h (cmd.bind k) (v >>= g) := by
  rw [Observes,sequence,first]
  cases v with
  | none => rfl
  | some pair => exact next pair.1 pair.2

theorem Observes.guard {b : Bool} (next : b = true → Observes h x f) :
    Observes h (insist b x) (do guard b; f) := by
  cases b with
  | false => rfl
  | true => exact next rfl

end JsProof.Flow.Linear.Query
