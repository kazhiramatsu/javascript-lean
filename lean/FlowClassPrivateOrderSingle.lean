import FlowClassPrivateOrderRead

/-! After the failed PutValue, perform IteratorClose where required.
    Lookup and invocation of return precede restoration of the error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open Objects.Assignment
open Objects.Assignment.Closing (returnKey)

def finalize : Option ObjectId → Operation V
  | none => .done .typeError
  | some it =>
    transform (getAt it returnKey) fun got =>
      Closing.finish .typeError (Closing.invoke closing it got)

theorem close_iff {it out} :
    Runs machine (finalize it) h out t ↔ Closed it h (out,t) := by
  rw [← ClassPrivateOrder.close_iff]
  cases it with
  | none => exact Implements.done _
  | some it =>
    rw [finalize,getAt,transformed (atomic _) _,ClassPrivateOrder.finalize,Closing.close]
    dsimp only [closing]
    cases Objects.get inert h it returnKey (.object it) h.nodes.length <;> rfl

def single (mode : Pattern) (n : Nat) (a : Address) : Operation V :=
  (prepare n mode).bind fun c =>
  (perform mode.loop a (extract c.1 mode)).bind fun
    | .typeError => finalize c.2
    | _ => .blocked "expected a failed write"

theorem single_iff {mode n out} :
    Runs machine (single mode n a) h out t ↔ Failed mode n a h (out,t) := by
  rw [single,prepare_iff]
  constructor
  · intro ran
    obtain ⟨tag,_,failed,last⟩ := Runs.bind_iff.mp ran
    cases tag with
    | typeError => exact ⟨_,(perform_iff (extract_iff ..)).mp failed,close_iff.mp last⟩
    | _ => cases last
  · rintro ⟨_,failed,closed⟩
    exact Runs.bind_iff.mpr
      ⟨.typeError,_,(perform_iff (extract_iff ..)).mpr failed,close_iff.mpr closed⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow
