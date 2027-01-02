import FlowWithEvalReference
import FlowClassRemove

/-!
The right-hand side may replace or delete the property. PutValue still
uses the original owner, with the heap after that expression. Only an
ordinary successful write can publish the value.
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
variable {S A B : Type} {h t u : Heap S} {c : Env.Context S} {rs : List Env.Record}
  {r : Env.Record} {v : V}

def put (c : Env.Context S) (r : Env.Record) (v : V) : Action S Unit :=
  match r with
  | .object i _ => WithEnvironment.putBinding c i v
  | .frame i => Flow.ObjectEffect.lift (fun h => c.store h i v)

theorem put_eq (c : Env.Context S) (r v h) : effect (put c r v) h = Env.write c h r v := by
  cases r with
  | object => exact WithEnvironment.putBinding_eq ..
  | frame => exact implementation_eq (Flow.ObjectEffect.atomic _) _

def set (c : Env.Context S) (r : Env.Record) (v : V) : Code (Heap S) V :=
  (put c r v).bind fun
  | .normal _ => .done v
  | _ => .blocked "failed PutValue"

def assign (c : Env.Context S) (rs : List Env.Record) (r : Env.Record) (right : Code (Heap S) V) :
    Code (Heap S) V :=
  (claim c rs r).bind fun _ => right.bind (set c r)

variable {x : Code (Heap S) V} {f : WithEval.RHS S}

theorem assign_eq (rhs : ∀ s, effect x s = f s) (c rs r h) :
    effect (assign c rs r x) h = WithEval.assign c rs r f h := by
  rw [assign,resume,claim_eq,WithEval.assign]
  apply continue_eq;intro t
  rw [sequence,rhs]
  apply continue_eq;rintro ⟨y,u⟩
  dsimp only
  rw [set,sequence,put_eq]
  apply continue_eq;rintro ⟨out,w⟩
  cases out with
  | normal answer => cases answer; rfl
  | _ => rfl

theorem order :
    Trace (assign c rs r x) h v t ↔
      ∃ u w, Trace (claim c rs r) h () u ∧ Trace x u v w ∧ Trace (put c r v) w (.normal ()) t := by
  rw [Trace,trace_iff,assign_eq (x := x) (f := effect x) (fun _ => rfl),WithEval.assign_iff]
  apply exists_congr;intro u
  apply exists_congr;intro w
  rw [claim_iff,Trace,trace_iff,Trace,trace_iff,put_eq]

theorem assigned_iff (rhs : ∀ s, effect x s = f s) :
    Trace (assign c rs r x) h v t ↔ WithEval.Assigned c rs r f h v t := by
  rw [Trace,trace_iff,assign_eq rhs,WithEval.assign_iff]

def remove (i : ObjectId) (name : String) : Code (Heap S) V :=
  (Flow.OrdinaryAccess.remove i (key name)).bind fun
  | .normal b => .done (flag b)
  | _ => .blocked "deletion was abrupt"

theorem remove_eq (i name) (h : Heap S) : effect (remove i name) h = (do
    let (.normal b,t) ← Test262.Properties.delete h i (key name) | none
    pure (flag b,t)) := by
  rw [remove,sequence,implementation_eq (Flow.OrdinaryAccess.remove_iff ..)]
  apply continue_eq;rintro ⟨out,t⟩
  cases out <;> rfl

end JsProof.Test262.WithEvalComposition
