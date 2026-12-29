import ObjectBufferFresh

/-!
Execute a batch of stores on an existing block. Each batch may supply
its own encoding. Even repeated writes to the same lane need not agree
on the representation of NaNs from different inputs. Equality with
ordinary replay only holds for bytes covered by this batch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.DataViews.Overlay

def applyTo (before : Bytes) (pick : Encoding) : History → Bytes
  | [] => before
  | u::us => u.span.write (pick u) (applyTo before pick us)

variable {log : History} {u : Update} {before : Bytes} {pick : Encoding} {b : ObjectId}

theorem effect (before : Bytes) (pick : Encoding) (u : Update) (log : History) :
    Stores u.span (pick u) (applyTo before pick log) (applyTo before pick (u::log)) :=
  u.span.stores _ _

theorem away (isolated : ∀ item ∈ log, b ≠ item.span.buffer) (pos : Nat) :
    applyTo before pick log b pos = before b pos := by
  induction log with
  | nil => rfl
  | cons u log ih =>
    exact ((effect before pick u log).outside b pos (.inl (isolated _ (.head _)))).trans
      (ih fun x h => isolated x (.tail _ h))

theorem covered (before : Bytes) (pick : Encoding) (seen : u ∈ log) (i : Nat) (fit : i < u.span.width) :
    applyTo before pick log u.span.buffer (u.span.start+i) =
      replay pick log u.span.buffer (u.span.start+i) := by
  induction seen with
  | head tail =>
    exact ((effect before pick u tail).inside i fit).trans
      ((recorded pick tail u).inside i fit).symm
  | tail v _ ih =>
    rw [applyTo,replay,Span.write,Span.write]
    split
    · rfl
    · exact ih

theorem fresh (before : Bytes) (b : ObjectId) (pick : Encoding) (log : History) (id pos : Nat) :
    applyTo (Fresh.allocate before b) pick log id pos = Fresh.commit before b pick log id pos := by
  induction log with
  | nil => rfl
  | cons _ _ ih =>
    rw [applyTo,Fresh.commit,Span.write,Span.write]
    split
    · rfl
    · exact ih

end JsProof.Objects.DataViews.Overlay
