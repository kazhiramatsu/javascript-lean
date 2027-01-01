import FlowClassPrivateFieldsAccess
import FlowClassPrivateFieldsCatch
import Test262ClassPrivateFieldsChain

/-! Thread the lexical holder binding as a result. The anonymous object
    used as a wrong receiver is allocated before the enclosing holder. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

abbrev Binding := Option ObjectId

def allocate (obj : Object) : ProgramStep ObjectId :=
  .action (fun h => some (h.allocate obj)) "allocate receiver"

def box (i : ObjectId) (fresh : Bool) : ProgramStep Binding :=
  (if fresh then allocate {} else .done i).bind fun id =>
  (allocate {properties := [(key "c",.fresh (.object id))]}).bind fun obj =>
  .done (some obj)

theorem box_iff {i fresh b} :
    Flow.Runs machine (box i fresh) h b t ↔ newHolder h i fresh = ⟨t,b⟩ := by
  rw [box]
  cases fresh with
  | true =>
    rw [ite_eq_left rfl,allocate,allocate_step,allocate,allocate_step,Flow.Runs.done_iff]
    exact ⟨fun ⟨eq,state⟩ => by rw [← eq,← state];rfl,fun eq => by
      cases eq
      exact ⟨rfl,rfl⟩⟩
  | false =>
    rw [Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,made,more⟩
      cases made
      rw [allocate,allocate_step,Flow.Runs.done_iff] at more
      obtain ⟨rfl,rfl⟩ := more
      rfl
    · intro eq
      cases eq
      exact ⟨_,_,.done ..,allocate_step.mpr (.done ..)⟩

def argument (b : Binding) (a : Address) : Argument → ProgramStep V
  | .instanceC => .done (.object a.receiver)
  | .holder => choose b fun i => .done (.object i)
  | .fresh => (allocate {}).bind fun i => .done (.object i)
  | .undef => .done .undef
  | .null => .done (.primitive .null)

theorem argument_iff {b arg v} :
    Flow.Runs machine (argument b a arg) h v t ↔
      ClassPrivateFields.argument ⟨h,b⟩ a arg = some (v,t) := by
  cases arg with
  | holder =>
    cases b with
    | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    | some i =>
      rw [argument,choose,Flow.Runs.done_iff,ClassPrivateFields.argument]
      change _ ↔ some (Value.object i,h) = some (v,t)
      rw [Option.some.injEq,pair_iff]
  | fresh =>
    rw [argument,allocate,allocate_step,Flow.Runs.done_iff,ClassPrivateFields.argument,
      Option.some.injEq,pair_iff]
  | _ => rw [argument,Flow.Runs.done_iff,ClassPrivateFields.argument,Option.some.injEq,pair_iff]

end JsProof.Test262.ClassPrivateFields.FieldFlow
