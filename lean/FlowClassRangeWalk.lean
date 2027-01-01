import FlowClassRangeAction

/-! Run a scheduled action list on the same heap. Abrupt completions
    preserve the completed prefix and all effects of the failing action. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def walk (m : Methods S Q R) : List Action → Code S Q R Unit
  | [] => .done (.normal ())
  | a :: rest => next (action m a) fun _ => walk m rest

theorem walk_iff (ok : Models sys m ops) (xs) :
    Implements sys (walk m xs) (fun h => ArrayRange.perform ops h xs) := by
  induction xs with
  | nil => exact Implements.done (Objects.Completion.normal ())
  | cons a _ ih => exact chain (action_iff ok a) fun _ => ih

theorem steps (ok : Models sys m ops) {xs h out t} :
    Runs sys (walk m xs) h out t ↔ ArrayRange.Steps ops h xs (out,t) :=
  (walk_iff ok xs).trans ArrayRange.perform_iff

theorem append (ok : Models sys m ops) {xs ys h t u out}
    (left : Runs sys (walk m xs) h (.normal ()) t)
    (right : Runs sys (walk m ys) t out u) :
    Runs sys (walk m (xs ++ ys)) h out u :=
  (steps ok).mpr (((steps ok).mp left).append ((steps ok).mp right))

theorem committed (ok : Models sys m ops) {xs h out t}
    (ran : Runs sys (walk m xs) h out t) (failed : out ≠ .normal ()) :
    ∃ before a after u, xs = before ++ a :: after ∧
      Runs sys (walk m before) h (.normal ()) u ∧ Runs sys (action m a) u out t := by
  obtain ⟨before,a,after,u,rfl,early,last⟩ := ((steps ok).mp ran).committed failed
  exact ⟨_,_,_,_,rfl,(steps ok).mpr early,(action_iff ok a).mpr last⟩

theorem failure (ok : Models sys m ops) {xs h out t u a}
    (early : Runs sys (walk m xs) h (.normal ()) u)
    (last : Runs sys (action m a) u out t)
    (failed : out ≠ .normal ()) (after : List Action) :
    Runs sys (walk m (xs ++ a :: after)) h out t := by
  apply append ok early
  apply (steps ok).mpr
  cases out with
  | normal v => cases v; exact False.elim (failed rfl)
  | typeError => exact .typeError ((action_iff ok a).mp last)
  | throwValue => exact .thrown ((action_iff ok a).mp last)

end JsProof.Flow.RangeSchedule
