import FlowCallerPolicyStack

/-!
Answer only after resolving the inherited caller getter. Every
invocation records the actual function, receiver and arguments and
preserves earlier log entries. The same stack is used for both reads.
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

def dispatch (pol : Policy) (kind : CallerPolicy.Kind) (stack : Stack) :
    Flow.OrdinaryAccess.Dispatcher Log Empty Empty :=
  fun fn self args => .read fun h =>
    .write {h with extra := h.extra ++ [(fn,self,args)]} <|
      (isolate stack (answer pol kind)).bind fun a => .done a.1.completion

theorem dispatch_eq (pol kind stack fn self args h) :
    effect (dispatch pol kind stack fn self args) h =
      some ((Policy.query pol kind stack).completion,
        {h with extra := h.extra ++ [(fn,self,args)]}) := by
  rw [dispatch,effect,effect,sequence,isolate_eq,answer_eq];rfl

theorem models (pol : Policy) (form : Form) :
    Flow.OrdinaryAccess.Dispatches machine (dispatch pol form.leaf form.frames)
      (getter pol form) := by
  intro fn self args h out t
  rw [runs_iff,dispatch_eq];rfl

def get (pol : Policy) (form : Form) (stack : Stack) : Action :=
  Flow.OrdinaryAccess.get (dispatch pol form.leaf stack) 6 (property .caller) receiver 2

theorem get_eq (pol) (form : Form) (h) :
    effect (get pol form form.frames) h =
      Objects.get (getter pol form) h 6 (property .caller) receiver 2 :=
  implementation_eq (Flow.OrdinaryAccess.get_iff (models pol form) ..) h

theorem get_iff {ans : Answer} :
    Trace (get pol form form.frames) (memory pol form start)
        ans.completion (memory pol form log) ↔ Access pol form start ans log := by
  rw [Trace,trace_iff,get_eq,Access,Objects.get_iff]

theorem accessed (pol : Policy) (form : Form) (start : Log) :
    effect (get pol form form.frames) (memory pol form start) =
      some ((pol.answer form).completion,memory pol form (pol.tick start)) :=
  trace_iff.mp (get_iff.mpr (CallerPolicy.access_step ..))

theorem standard (form : Form) (log : Log) :
    Trace (get .thrower form form.frames) (memory .thrower form log)
      .typeError (memory .thrower form (Policy.thrower.tick log)) :=
  trace_iff.mpr (accessed .thrower form log)

theorem blocked {kind : CallerPolicy.Kind} {site tail fn self args}
    {x : V} (done : Trace (dispatch pol kind (⟨site,true⟩::tail) fn self args)
      h (.normal x) t) : x ≠ .object 8 := by
  rw [Trace,trace_iff,dispatch_eq] at done
  intro leaks
  have matchResult : (pol.query kind (⟨site,true⟩::tail)).completion =
      Answer.disclosed.completion := (Prod.mk.inj (Option.some.inj done)).1.trans
        (congrArg Objects.Completion.normal leaks)
  exact CallerPolicy.strict_hidden pol kind _ _ rfl
    (CallerPolicy.Answer.injective matchResult)

end JsProof.Test262.CallerPolicyComposition
