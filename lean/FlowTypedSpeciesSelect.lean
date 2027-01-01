import FlowClassOrdinaryGet
import ObjectSpeciesConstructor

/-! General SpeciesConstructor with ordinary getter dispatch. A failed
Get on either key retains the effects at that point and bypasses the
continuation. Null selects the intrinsic only at the second Get. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.SpeciesSelection
open Objects
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open Objects.SpeciesConstructor (Ops ctorKey)
variable {S Q R : Type} {sys : System (Heap S) Q R} {fire : Dispatcher S Q R} {ops : Ops S}

def finish (ops : Ops S) (v : Objects.Value) : Code S Q R ObjectId := .read fun h =>
  let result := SpeciesConstructor.finish ops v h
  .write result.2 (.done result.1)

theorem finish_iff (ops : Ops S) (v : Objects.Value) :
    Implements sys (finish ops v) (fun h => some (SpeciesConstructor.finish ops v h)) := by
  intro h out t
  rw [finish,Runs.read_iff,Runs.write_iff,Runs.done_iff,Option.some.injEq]
  cases SpeciesConstructor.finish ops v h
  exact ⟨fun ⟨a,b⟩ => (by cases a; cases b; rfl),Prod.mk.inj⟩

def inspect (ops : Ops S) (fire : Dispatcher S Q R) : Objects.Value → Code S Q R ObjectId
  | .primitive .undef => .done (.normal ops.intrinsic)
  | .object i =>
    next (OrdinaryAccess.get fire i (.symbol ops.species) (.object i) ops.fuel) (finish ops)
  | _ => .done .typeError

theorem inspect_iff (valid : Dispatches sys fire ops.getter) (v : Objects.Value) :
    Implements sys (inspect ops fire v) (SpeciesConstructor.inspect ops v) := by
  cases v with
  | symbol => exact Implements.done _
  | primitive d => cases d <;> exact Implements.done _
  | object i => exact ObjectEffect.chain (OrdinaryAccess.get_iff valid _ _ _ _) (finish_iff ops)

def select (ops : Ops S) (fire : Dispatcher S Q R) (id : ObjectId) : Code S Q R ObjectId :=
  next (OrdinaryAccess.get fire id ctorKey (.object id) ops.fuel) (inspect ops fire)

theorem select_iff (valid : Dispatches sys fire ops.getter) (id : ObjectId) :
    Implements sys (select ops fire id) (fun h => SpeciesConstructor.run ops h id) :=
  ObjectEffect.chain (OrdinaryAccess.get_iff valid _ _ _ _) (inspect_iff valid)

end JsProof.Flow.SpeciesSelection
