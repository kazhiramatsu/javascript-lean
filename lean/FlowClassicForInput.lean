import FlowClassBoxing
import FlowAnnexEvalCells
import Test262ClassicForInput

/-!
Only a same-kind primitive can enter the wrapper branch. It allocates
an ordinary object, registers the primitive slot, and preserves both
as distinct inputs to the first loop test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicFor (Input Store point prototypes proto remember)
open Objects.Properties (truthy)
variable {x : Input} {v : Objects.Value} {h : Store}


def realm : Objects.Boxing.Realm (Option Objects.Value) := ⟨0,proto,remember⟩

def create : Input → Code Store Objects.Value
  | .primitive d => .done (.primitive d)
  | .literal b => .read fun s =>
    let (i,t) := s.allocate (point b)
    .write t (.done (.object i))
  | .wrapped d => fetch (proto (.primitive d)) fun _ =>
    (Flow.ObjectWrapper.wrap realm (.primitive d)).bind fun
      | .normal i => .done (.object i)
      | _ => .blocked "wrapper construction failed"

theorem create_eq (x : Input) : effect (create x) prototypes = ClassicFor.create x := by
  cases x with
  | primitive | literal => rfl
  | wrapped d =>
    rw [create,Flow.Linear.lookup,ClassicFor.create]
    cases proto (.primitive d) with
    | none => rfl
    | some i =>
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,Flow.ObjectWrapper.wrap_effect]
      change (ClassicFor.box (.primitive d) >>= _) = _
      cases ClassicFor.box (.primitive d) with
      | none => rfl
      | some result =>
        obtain ⟨out,t⟩ := result
        cases out <;> rfl

theorem create_iff : Trace (create x) prototypes v h ↔ ClassicFor.Created x v h := by
  rw [Trace,trace_iff,create_eq,ClassicFor.create_iff]

theorem wrapper {d : Values.Datum} (tr : Trace (create (.wrapped d)) prototypes v h) :
    truthy v = true ∧ h.extra = some (.primitive d) ∧
    ∃ i obj, v = .object i ∧ prototypes.node i = none ∧ h.node i = some obj ∧
      Objects.Assign.wrapper proto (.primitive d) = some obj :=
  (create_iff.mp tr).privateSlot

end JsProof.Test262.ClassicForComposition
