import FlowLinear
import FlowSeries

/-! A partial instruction that updates the shared world and returns
    no additional value. Its reference function may be recursive,
    request-free plans can still contain many reads and writes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Commands
open VM (Trace start)

variable {W C : Type} {step : C → Code W Unit} {run : W → C → Option W}
    {walk : W → List C → Option W} {s t : W} {cmd : Code W Unit} {out : Option W}

def receipt (s : W) : Unit × W := ((),s)

theorem exact_run (eq : effect cmd s = out.map receipt) :
    Runs machine cmd s () t ↔ out = some t := by
  rw [runs_iff,eq]
  cases out with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u => constructor <;> intro ok <;> cases ok <;> rfl

theorem trace (eq : effect cmd s = out.map receipt) :
    Trace expansion (start cmd s) (start (.done ()) t) ↔ out = some t :=
  VM.execution_iff.trans (exact_run eq)

theorem series (one : ∀ x s, effect (step x) s = (run s x).map receipt)
    (nil : ∀ s, walk s [] = some s)
    (cons : ∀ s x xs, walk s (x::xs) = (run s x >>= fun u => walk u xs))
    (s : W) (items : List C) :
    effect (Series.compile step items) s = (walk s items).map receipt := by
  induction items generalizing s with
  | nil => rw [nil]; rfl
  | cons x xs ih =>
    rw [Series.compile,sequence,one,cons]
    cases run s x with
    | none => rfl
    | some u => exact ih u

theorem series_trace (one : ∀ x s, effect (step x) s = (run s x).map receipt)
    (nil : ∀ s, walk s [] = some s)
    (cons : ∀ s x xs, walk s (x::xs) = (run s x >>= fun u => walk u xs))
    (items : List C) :
    Trace expansion (start (Series.compile step items) s) (start (.done ()) t) ↔
      walk s items = some t :=
  trace (series one nil cons s items)

end JsProof.Flow.Linear.Commands
