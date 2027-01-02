import FlowCallerPolicyGet

/-!
Short circuit in the getter's post-state. Only a falsy read with
the guard present takes the second access. The supported second
receiver is null, so no key conversion or property hook can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallerPolicyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open GeneratorMeta (V key str num)
open Values (Text)
open Objects (Object ObjectId Heap Calls)
open FunctionAccess (Store Log property receiver readEvent)
open CallerPolicy (Policy Answer Mode Kind Form Via Arg Stack Site SourceKind End
  ordinary localStrict memory opOf getter Access Reads Execution plainResult activeResult)
open StrictCallerComposition (Reply Action)
variable {h t : Store} {pol : Policy} {form : Form} {start log : Log}
  {m : Mode} {p : CallerPolicy.Program} {out : End} {reply : Reply}

open Flow.ObjectEffect (next)

def accessNull : V → Action
  | .primitive .null => .done .typeError
  | _ => .blocked "unexpected second receiver"

theorem on_null (h : Store) :
    Trace (accessNull (.primitive .null)) h .typeError h ∧ CallerPolicy.NullRead h :=
  ⟨done_iff.mpr ⟨rfl,rfl⟩,CallerPolicy.null_base h⟩

def readBody (pol : Policy) (form : Form) (stack : Stack) : Action :=
  next (get pol form stack) fun first =>
    if form.guardOr then
      if Objects.Properties.truthy first then .done (.normal first)
      else next (get pol form stack) accessNull
    else .done (.normal first)

def after (pol : Policy) (form : Form) (log : Log) :=
  let read := CallerPolicy.read pol form log
  (read.1,memory pol form read.2)

theorem readBody_eq (pol : Policy) (form : Form) (start : Log) :
    effect (readBody pol form form.frames) (memory pol form start) =
      some (after pol form start) := by
  rw [readBody,next,sequence,accessed,after,CallerPolicy.read]
  cases ans : pol.answer form with
  | hidden =>
    dsimp only [Bind.bind,Option.bind,Answer.completion,Flow.ObjectEffect.continueWith]
    cases form.guardOr with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_right (show
        ¬ Objects.Properties.truthy (.primitive .null) = true by decide),
        next,sequence,accessed,ans];rfl
  | _ => cases form.guardOr <;> rfl

theorem read_iff :
    Trace (readBody pol form form.frames) (memory pol form start) reply (memory pol form log) ↔
      Reads pol form start reply log := by
  rw [Trace,trace_iff,readBody_eq,CallerPolicy.reads_iff,after,Option.some.injEq]
  cases CallerPolicy.read pol form start with
  | mk result next =>
    constructor
    · intro eq
      obtain ⟨answer,heaps⟩ := Prod.mk.inj eq
      exact Prod.ext answer (congrArg Heap.extra heaps)
    · intro eq; cases eq; rfl

theorem twice (guarded : form.guardOr = true) (sloppy : form.leaf = .sloppy) (log : Log) :
    Trace (readBody .active form form.frames) (memory .active form log)
      .typeError (memory .active form (Policy.active.tick (Policy.active.tick log))) :=
  read_iff.mpr (CallerPolicy.reads_iff.mpr (CallerPolicy.twice guarded sloppy log))

end JsProof.Test262.CallerPolicyComposition
