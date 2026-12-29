import ObjectBufferReplay

/-!
ECMA-262 (2025) §§25.1.3.1, 25.1.3.18. Replay an allocation and its
subsequent writes in a nonempty heap. The new block is zero-initialized
and allocated at a fresh slot by the caller. A write history confined to
that slot leaves every other block unchanged. No choice of encoding can
affect this frame theorem. The initialized block agrees with ordinary
replay, including when a later write overwrites an earlier write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews.Fresh

def allocate (memory : Bytes) (target : ObjectId) : Bytes :=
  fun b i => if b = target then 0 else memory b i

def commit (memory : Bytes) (target : ObjectId) (pick : Encoding) : History → Bytes
  | [] => allocate memory target
  | u :: us => u.span.write (pick u) (commit memory target pick us)

def Confined (target : ObjectId) (log : History) : Prop :=
  ∀ u ∈ log, u.span.buffer = target

variable {memory : Bytes} {target b : ObjectId} {log : History}

theorem untouched (bound : Confined target log) (outside : b ≠ target) (pick : Encoding)
    (memory : Bytes) (i : Nat) : commit memory target pick log b i = memory b i := by
  induction log with
  | nil => rw [commit,allocate,ite_eq_right outside]
  | cons u log ih =>
    have separate : b ≠ u.span.buffer := by rw [bound u (.head _)];exact outside
    exact ((u.span.stores (pick u) (commit memory target pick log)).outside b i
      (.inl separate)).trans (ih (fun x m => bound x (.tail _ m)))

theorem result (target : ObjectId) (pick : Encoding) (log : History) (memory : Bytes) (i : Nat) :
    commit memory target pick log target i = replay pick log target i := by
  induction log with
  | nil => rw [commit,allocate,ite_eq_left rfl];rfl
  | cons u log ih =>
    rw [commit,replay,Span.write,Span.write]
    split
    · rfl
    · exact ih

structure Layout (before after : Bytes) (target : ObjectId) (pick : Encoding)
    (log : History) : Prop where
  effects : after = commit before target pick log
  unchanged : ∀ b, b ≠ target → ∀ i, after b i = before b i
  initialized : ∀ i, after target i = replay pick log target i

theorem layout (bound : Confined target log) (memory : Bytes) (pick : Encoding) :
    Layout memory (commit memory target pick log) target pick log :=
  ⟨rfl,fun _ ne => untouched bound ne pick memory,result _ _ _ _⟩

end JsProof.Objects.DataViews.Fresh
