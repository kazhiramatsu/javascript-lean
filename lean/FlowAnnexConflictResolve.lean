import FlowAnnexEvalPublication
import FlowAnnexIterationSingle
import Test262AnnexConflictScope

/-!
Resolve the name one environment record at a time. Abrupt HasBinding
results stop the lookup and keep the resulting heap. A reference error
requires GetValue on the unresolved reference. The typeof query
performs resolution independently and never calls GetValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexConflictComposition
open Objects Objects.Compound Flow.Linear AnnexConflict
open Values (Text)
open AnnexEval (State V Home Form)
open GeneratorMeta (ascii key)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {site : Site} {form : Form}
   {s t : State} {home : Home} {text : Text} {strict : Bool}


open Env (Record Context)
open Flow.ObjectEffect (next lift)
variable {S : Type}

def resolve (c : Context S) : List Record →
    Code (Heap S) (Objects.Completion (Option Record))
  | [] => .done (.normal none)
  | r::rest =>
    next (lift (fun h => Env.has c h r)) fun present =>
      if present then .done (.normal (some r)) else resolve c rest

theorem resolution (c : Context S) (records : List Record) :
    Flow.Effect.Implements machine (resolve c records)
      (fun h => Env.resolve c h records) := by
  induction records with
  | nil => exact Flow.Effect.Implements.done _
  | cons r rest ih =>
    rw [resolve]
    apply Flow.ObjectEffect.chain (g := fun (hit : Bool) (t : Heap S) =>
      if hit then some (.normal (some r),t) else Env.resolve c t rest) (Flow.ObjectEffect.atomic _)
    intro hit
    cases hit with
    | false => exact ih
    | true => exact Flow.Effect.Implements.done _

theorem resolve_iff {c : Context S} {records h r u} :
    Trace (resolve c records) h r u ↔ Env.Resolves c h records (r,u) :=
  Flow.VM.execution_iff.trans ((resolution c records).trans Env.resolve_iff)

def valueOf (c : Context S) (records : List Record) :=
  next (resolve c records) (fun ptr => lift (fun h => Env.read c h ptr))

theorem throws {c : Context S} {records h e t}
    (missing : Trace (resolve c records) h (.normal none) h) :
    Trace (valueOf c records) h (.throwValue e) t ↔ c.referenceError h = (e,t) := by
  rw [Trace,trace_iff,valueOf,next,sequence,trace_iff.mp missing]
  change effect (Flow.ObjectEffect.lift (fun s => Env.read c s none)) h =
    some (.throwValue e,t) ↔ _
  rw [implementation_eq (Flow.ObjectEffect.atomic _),Env.read,Env.missing,Option.some.injEq,
    Prod.mk.injEq,Objects.Completion.throwValue.injEq]
  exact Prod.mk.injEq _ _ _ _ |>.symm.to_iff

def testContext := TryCatch.context false "f"

def absent : Code TryCatch.World Unit :=
  (resolve testContext TryCatch.scopes).bind fun
    | .normal none => .done ()
    | _ => .blocked "typeof requires an unresolved identifier"

def raised : Code TryCatch.World Unit :=
  (valueOf testContext TryCatch.scopes).bind fun
    | .throwValue (.object 5) => .done ()
    | _ => .blocked "expected the ReferenceError"

end JsProof.Test262.AnnexConflictComposition
