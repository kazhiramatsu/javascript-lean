import ObjectArrayRangeAction

/-! Every step receives the preceding heap. On abrupt completion no
later step runs. The result heap can include a partial exchange. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayRange

variable {S : Type}

def perform (ops : Ops S) (h : Heap S) : List Action → Option (Outcome S Unit)
  | [] => some (.normal (),h)
  | a :: tail =>
    (a.perform ops h).bind fun first =>
      Outcome.bind first (fun _ t => perform ops t tail)

inductive Steps (ops : Ops S) : Heap S → List Action → Outcome S Unit → Prop where
  | done : Steps ops h [] (.normal (),h)
  | more : Action.perform ops h a = some (.normal (),t) → Steps ops t tail out →
      Steps ops h (a :: tail) out
  | thrown : Action.perform ops h a = some (.throwValue e,t) →
      Steps ops h (a :: tail) (.throwValue e,t)
  | typeError : Action.perform ops h a = some (.typeError,t) →
      Steps ops h (a :: tail) (.typeError,t)

variable {ops : Ops S} {h t : Heap S} {jobs : List Action} {out other : Outcome S Unit}

theorem Steps.result (ok : Steps ops h jobs out) : perform ops h jobs = some out := by
  induction ok with
  | done => rfl
  | thrown failed | typeError failed => rw [perform,failed]; rfl
  | more first _ ih => rw [perform,first]; exact ih

theorem perform_iff : perform ops h jobs = some out ↔ Steps ops h jobs out := by
  refine ⟨?_,Steps.result⟩
  intro ok
  induction jobs generalizing h with
  | nil => cases ok; exact .done
  | cons a tail ih =>
    rw [perform] at ok
    obtain ⟨⟨reply,next⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    cases reply with
    | normal token => cases token; exact .more first (ih rest)
    | typeError => cases rest; exact .typeError first
    | throwValue => cases rest; exact .thrown first

theorem Steps.deterministic (left : Steps ops h jobs out) (right : Steps ops h jobs other) :
    out = other := Option.some.inj (left.result.symm.trans right.result)

theorem Steps.append {tail : List Action} (earlier : Steps ops h jobs (.normal (),t))
    (later : Steps ops t tail out) : Steps ops h (jobs ++ tail) out := by
  induction jobs generalizing h with
  | nil => cases earlier; exact later
  | cons a rest ih =>
    cases earlier with
    | more first completed => exact .more first (ih completed)

theorem Steps.committed (ok : Steps ops h jobs out) (failed : out.1 ≠ .normal ()) :
    ∃ before a after prior,
      jobs = before ++ a :: after ∧ Steps ops h before (.normal (),prior) ∧
      Action.perform ops prior a = some out := by
  induction ok with
  | done => exact False.elim (failed rfl)
  | thrown stopped | typeError stopped => exact ⟨[],_,_,_,rfl,.done,stopped⟩
  | more first _ ih =>
    obtain ⟨before,a,after,prior,rfl,completed,stop⟩ := ih failed
    exact ⟨_ :: before,a,after,prior,rfl,.more first completed,stop⟩

theorem Steps.stops_after {tail : List Action}
    (ok : Steps ops h jobs out) (failed : out.1 ≠ .normal ()) :
    Steps ops h (jobs ++ tail) out := by
  induction ok with
  | done => exact False.elim (failed rfl)
  | thrown stopped => exact .thrown stopped
  | typeError stopped => exact .typeError stopped
  | more first _ ih => exact .more first (ih failed)

-- Reusing a sequence of old indexed actions preserves the completion
-- and all heap effects, including any writes before an exception.
theorem lifted {xs : List ArrayEdit.Action} {tr : ArrayEdit.Trace S}
    (ok : ArrayEdit.Steps ops.edit h xs tr) :
    Steps ops h (xs.map Action.edit) (tr.result,tr.heap) := by
  induction ok with
  | done => exact .done
  | more first _ ih => exact .more first ih
  | thrown failed => exact .thrown failed
  | typeError failed => exact .typeError failed

end JsProof.Objects.ArrayRange
