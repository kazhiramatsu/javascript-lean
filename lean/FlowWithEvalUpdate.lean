import FlowWithEvalAssign
import FlowClassOrdinaryBuild
import Test262WithEval

/-!
The starting heap is built from the literal. Each object or function
gets the next fresh address and function bodies are registered there.
The deleting expression writes the result of deletion to a distinct
property while the global binding is preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open Objects.Compound
open WithEnvironment (Action)
open GeneratorMeta (V key num str flag)
open WithEval (globalScope environment)
open WithEval (Store Atom Item Update Access Probe Check Recovery scope)
variable {h t u : Store} {v : V} {op : Update} {p : WithEval.Program}

def allocate (i : Item) : Code Store V :=
  match i with
  | .atom a => .done a.value
  | _ => (Flow.OrdinaryAccess.fresh i.node).bind fun id => .read fun h =>
      .write {h with extra := i.code id ++ h.extra} (.done (.object id))

theorem allocate_eq (i h) : effect (allocate i) h = some (WithEval.allocate i h) := by
  cases i <;> rfl

def seed (p : WithEval.Program) : Store :=
  ⟨[WithEval.global p.outer p.handler.isSome,{}],[]⟩

def create (p : WithEval.Program) : Code Store Unit :=
  (allocate p.old).bind fun x => .read fun h =>
    .write (h.setNode 1 (WithEval.holder x p.update.deleting)) (.done ())

theorem create_eq (p) : store (create p) (seed p) = some p.start := by
  rw [create,store_bind,allocate_eq];rfl

def enter : Code Store Unit :=
  (load (scope "myObj") [globalScope] globalScope).bind fun
    | .object 1 => .done ()
    | _ => .blocked "unexpected with holder"

theorem enter_eq (h) : store enter h = WithEval.enter h := by
  rw [enter,store_bind,load_eq,WithEval.enter]
  apply continue_eq
  rintro ⟨v,u⟩
  cases v with
  | object i => match i with
    | 0 | 1 | _+2 => rfl
  | _ => rfl

def rhs : Update → Code Store V
  | .set i => allocate i
  | .remove =>
      (claim (scope "p1") [environment,globalScope] environment).bind fun _ => remove 1 "p1"

theorem rhs_eq (op : Update) (h) : effect (rhs op) h = op.rhs h := by
  cases op with
  | set i => exact allocate_eq ..
  | remove =>
    rw [rhs,resume,claim_eq,Update.rhs,WithEval.removeProperty]
    apply continue_eq;intro t
    rw [remove_eq];apply continue_eq;rintro ⟨out,u⟩;cases out <;> rfl

def update (op : Update) : Code Store V :=
  enter.bind fun _ => assign (scope op.name) [environment,globalScope] environment (rhs op)

theorem update_eq (op h) : effect (update op) h = WithEval.execute op h := by
  rw [update,resume,enter_eq,WithEval.execute]
  exact continue_eq fun _ => assign_eq (rhs_eq _) ..

theorem update_iff : Trace (update op) h v t ↔ WithEval.Executed op h v t := by
  rw [Trace,trace_iff,update_eq,WithEval.execute_iff]

theorem outside {outer old caught} (ok : Trace (update op)
    (WithEval.initial outer old op.deleting caught) v t) :
    t.node 0 = some (WithEval.global outer caught) ∧
      Trace (load (scope "p1") [globalScope] globalScope) t outer.value t := by
  rw [Trace,trace_iff,load_eq]
  exact WithEval.outside_preserved (WithEval.execute_iff.mpr (update_iff.mp ok))

end JsProof.Test262.WithEvalComposition
