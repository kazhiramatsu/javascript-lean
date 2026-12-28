import Test262ChainAwaitResumeRules

/-!
A failed resume and a failed verify forward the reason to different
derived promises. The receiver example forwards the first result
unchanged before verification, including an abrupt completion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.ChainAwait
open Async (Outcome unitResult)

inductive Dispatch (f : Nat) (s : Data) : Async.Job Tag → Data → Actions → Prop
  | resume {k e rest ending v t ops} : Advance f s k e rest ending v t ops →
      Dispatch f s (.resume k e rest ending,.fulfilled v) t ops
  | abort {k e rest ending reason} : Dispatch f s (.resume k e rest ending,.rejected reason)
      s [.settle 0 (.rejected reason)]
  | leave {r} : Dispatch f s (.leave,r) s [.settle 1 r]
  | same {a b} : Harness.same a b = true →
      Dispatch f s (.verify a,.fulfilled (.scalar b)) (note s a b) [.settle 2 unitResult]
  | different {a b} : Harness.same a b = false →
      Dispatch f s (.verify a,.fulfilled (.scalar b)) (note s a b) [.settle 2 (.rejected (.testError 0))]
  | error {a e} : Dispatch f s (.verify a,.rejected e) s [.settle 2 (.rejected e)]
  | report {plain r args} : Record plain r args →
      Dispatch f s (.report plain,r)
        {s with reports := s.reports ++ [args],failed := s.failed || r.isRejection}
        [.settle (if plain then 3 else 2) unitResult]

theorem dispatch_iff {f s j t ops} : react f s j = some (t,ops) ↔ Dispatch f s j t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := j
    cases tag with
    | resume =>
      cases r with
      | fulfilled => exact .resume (advance_iff.mp h)
      | rejected => cases h; exact .abort
    | leave => cases h; exact .leave
    | verify a =>
      cases r with
      | rejected => cases h; exact .error
      | fulfilled v =>
        cases v with
        | scalar b =>
          rw [react] at h
          cases eq : Harness.same a b <;> rw [eq] at h <;> cases h
          · exact .different eq
          · exact .same eq
        | _ => cases h
    | report plain => cases h; exact .report (record plain r)
  · intro h
    cases h with
    | resume step => exact advance_iff.mpr step
    | same eq | different eq => rw [react,eq]; rfl
    | report ok => rw [react,record_unique ok]
    | _ => rfl

inductive Initial (p : Program) : Data → Actions → Prop
  | record {s ops} : Start p s ops → Initial p {s with path := []} ops

inductive Reaction (f : Nat) (s : Data) (j : Async.Job Tag) : Data → Actions → Prop
  | record {t ops} : Dispatch f s j t ops → Reaction f s j {t with path := s.path ++ [mark j]} ops

theorem initial_iff {p s ops} : (driver p).start = some (s,ops) ↔ Initial p s ops := by
  constructor
  · intro h
    cases eq : start p with
    | none => rw [driver] at h; dsimp only at h; rw [eq] at h; cases h
    | some x =>
      obtain ⟨d,xs⟩ := x
      rw [driver] at h
      dsimp only at h
      rw [eq] at h
      cases h
      exact .record (start_iff.mp eq)
  · rintro ⟨step⟩
    rw [driver]
    dsimp only
    rw [start_iff.mpr step]
    rfl

theorem reaction_iff {p f s j t ops} :
    (driver p).next f s j = some (t,ops) ↔ Reaction f s j t ops := by
  constructor
  · intro h
    rw [driver] at h
    dsimp only at h
    cases eq : react f s j with
    | none => rw [eq] at h; cases h
    | some x =>
      obtain ⟨d,xs⟩ := x
      rw [eq] at h
      cases h
      exact .record (dispatch_iff.mp eq)
  · rintro ⟨step⟩
    rw [driver]
    dsimp only
    rw [dispatch_iff.mpr step]
    rfl

end JsProof.Test262.ChainAwait
