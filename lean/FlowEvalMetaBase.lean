import FlowClassOrdinaryBuild
import FlowAnnexIterationPull
import Test262FunctionNewConstruct

/-!
A base constructor over arbitrary prototype lookups and compiled bodies.
This refines FunctionNew.Base for one call. Like JSCert's run_expr_new,
the constructor chooses the receiver only after reading the prototype.
ES2025 additionally uses the realm fallback supplied for newTarget.
A throwing getter bypasses allocation. An object result replaces the
receiver and a primitive result selects the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBaseComposition
open Flow.Linear
open GeneratorMeta (V key)
open Objects (Heap ObjectId Calls Object)
open FunctionNew.Base (Body result)
open AnnexEvalComposition (Trace)
variable {S : Type} {h t : Heap S} {call : Calls S} {fallback target fuel : Nat}


abbrev Compiled (S : Type) := ObjectId → Code (Heap S) (Objects.Completion V)

def Models (source : Body S) (body : Compiled S) :=
  ∀ i s, effect (body i) s = source i s

variable {source : Body S} {body : Compiled S}

def fresh (o : Object) : Code (Heap S) ObjectId := Flow.OrdinaryAccess.fresh o

theorem fresh_eq (o : Object) (h : Heap S) : effect (fresh o) h = some (h.allocate o) := rfl

def resume (body : Compiled S) (fallback : ObjectId) (p : V) : Code (Heap S) (Objects.Completion V) :=
  (fresh (FunctionNew.Base.fresh fallback p)).bind fun i =>
    (body i).bind fun out => .done (out.map (result i))

theorem resume_eq (modeled : Models source body) (fallback : ObjectId) (p : V) (h : Heap S) :
    effect (resume body fallback p) h = FunctionNew.Base.resume source fallback p h := by
  rw [resume,sequence,fresh_eq,FunctionNew.Base.resume]
  dsimp only [Option.bind,Bind.bind]
  rw [sequence,modeled];rfl

def construct (call : Calls S) (body : Compiled S) (fallback target : ObjectId) (fuel : Nat) :
    Code (Heap S) (Objects.Completion V) :=
  Flow.ObjectEffect.next
    (AnnexIteration.read call target (key "prototype") (.object target) fuel)
    (resume body fallback)

theorem construct_eq (modeled : Models source body) (call : Calls S)
    (fallback target : ObjectId) (fuel : Nat) (h : Heap S) :
    effect (construct call body fallback target fuel) h =
      FunctionNew.Base.construct call source fallback target fuel h := by
  rw [construct,Flow.ObjectEffect.next,sequence,AnnexIteration.read_eq,FunctionNew.Base.construct]
  apply continue_eq
  rintro ⟨c,t⟩
  cases c with
  | normal p => exact resume_eq modeled ..
  | _ => rfl

theorem construct_iff {out} (modeled : Models source body) :
    Trace (construct call body fallback target fuel) h out t ↔
      FunctionNew.Base.Constructed call source fallback target fuel h (out,t) := by
  rw [Trace,trace_iff,construct_eq modeled,FunctionNew.Base.construct_iff]

theorem enters {p : V} {u : Heap S} {out}
    (prototype : Trace (AnnexIteration.read call target (key "prototype") (.object target) fuel)
      h (.normal p) t)
    (ran : Trace (body (t.allocate (FunctionNew.Base.fresh fallback p)).1)
      (t.allocate (FunctionNew.Base.fresh fallback p)).2 out u) :
    Trace (construct call body fallback target fuel) h
      (out.map (result (t.allocate (FunctionNew.Base.fresh fallback p)).1)) u := by
  rw [Trace,trace_iff,construct,Flow.ObjectEffect.next,sequence,trace_iff.mp prototype]
  dsimp only [Flow.ObjectEffect.continueWith,Option.bind,Bind.bind]
  rw [resume,sequence,fresh_eq]
  dsimp only [Option.bind,Bind.bind]
  rw [sequence,trace_iff.mp ran];rfl

theorem stops {ex}
    (raised : Trace (AnnexIteration.read call target (key "prototype") (.object target) fuel)
      h (.throwValue ex) t) :
    Trace (construct call body fallback target fuel) h (.throwValue ex) t := by
  rw [Trace,trace_iff,construct,Flow.ObjectEffect.next,sequence,trace_iff.mp raised];rfl

end JsProof.Test262.EvalBaseComposition
