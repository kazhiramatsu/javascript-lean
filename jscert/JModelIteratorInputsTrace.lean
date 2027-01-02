import JModelIteratorInputsObserve

/-!
The stricter plan emits the actual completion of each invocation, including early errors and freshly suspended helpers. Its final heap and ordered events split at any statement boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
abbrev Events := List (Objects.Completion V)
variable {cmd : IteratorInputs.Statement} {cs ds : List IteratorInputs.Statement} {log : Events}

def step (cmd : IteratorInputs.Statement) :=
  (invoke cmd.request).bind (validate cmd.want)

theorem step_iff :
    Ends (step cmd) s result u ↔
      IteratorInputs.invoke s cmd.request = some (result,u) ∧
      (!(data u.heap).invalid) = true ∧ IteratorInputs.checkResult cmd.want (result,u) = true := by
  rw [step,AsyncMachine.bind,Bool.not_eq_true',result_iff]
  constructor
  · rintro ⟨v,t,call,seen⟩
    obtain ⟨clean,check,rfl,rfl⟩ := validate_iff.mp seen
    rw [relation,Flow.Linear.runs_iff,invoke_eq] at call
    exact ⟨call,clean,check⟩
  · rintro ⟨run,clean,seen⟩
    exact ⟨_,_,Flow.Linear.trace_iff.mpr ((invoke_eq _ _).trans run),
      validate_iff.mpr ⟨clean,seen,rfl,rfl⟩⟩

def schedule := Flow.Events.compile step

theorem append :
    Ends (schedule (cs ++ ds)) s log u ↔ ∃ first t last,
      Ends (schedule cs) s first t ∧ Ends (schedule ds) t last u ∧ log = first ++ last :=
  Flow.Events.trace_append

theorem length (run : Ends (schedule cs) s log u) : log.length = cs.length :=
  Flow.Events.length (relation.mp run)

theorem run_iff :
    (∃ log, Ends (schedule cs) s log u) ↔ IteratorInputs.run s cs = some u := by
  induction cs generalizing s with
  | nil =>
    constructor
    · rintro ⟨_,h⟩
      cases relation.mp h
      rfl
    · intro h; cases h; exact ⟨[],relation.mpr .done⟩
  | cons cmd rest ih =>
    constructor
    · rintro ⟨log,run⟩
      obtain ⟨v,t,tail,one,more,_⟩ := Flow.Events.cons.mp (relation.mp run)
      obtain ⟨call,clean,seen⟩ := step_iff.mp (relation.mpr one)
      rw [IteratorInputs.run,call]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [clean,seen]
      exact ih.mp ⟨tail,relation.mpr more⟩
    · intro ran
      obtain ⟨⟨v,t⟩,call,more⟩ := Assign.bind_some_iff.mp ran
      obtain ⟨_,valid,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp more
      obtain ⟨es,last⟩ := ih.mpr tail
      exact ⟨v::es,relation.mpr (Flow.Events.cons.mpr ⟨v,t,es,
        relation.mp (step_iff.mpr ⟨call,GeneratorMeta.guarded valid,GeneratorMeta.guarded hit⟩),
        relation.mp last,rfl⟩)⟩

end JsProof.JSCert.Registered.IteratorInputVM
