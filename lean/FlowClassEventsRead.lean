import FlowClassEvents
import FlowClassInspectThen

/-! Sequence observations without changing the world. Both the
    argument and the postcondition evaluators use this construction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Query
variable {W C A : Type} {s : W} {op : C → Code W A} {first : C → Option A}
    {walk : List C → Option (List A)}

theorem read_all (read : ∀ c, Reads s (op c) (first c))
    (nil : walk [] = some [])
    (cons : ∀ c cs, walk (c::cs) = (do let v ← first c; return v :: (← walk cs)))
    (cs : List C) :
    Reads s (Events.compile op cs) (walk cs) := by
  induction cs with
  | nil => rw [nil]; rfl
  | cons c cs ih =>
    rw [Events.compile,cons]
    apply (read c).bind
    intro v
    exact ih.map (k := List.cons v)

end JsProof.Flow.Linear.Query
