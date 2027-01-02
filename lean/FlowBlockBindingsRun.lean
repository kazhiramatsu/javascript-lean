import FlowBlockBindingsScope

/-!
Composition of statement lists, catch, finally and a function call.
Finally always executes after a delivered completion. A handler enters
only for a thrown value. The inner function must complete normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockBindingsComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open BlockBindings (State Cmd Op Exit Binder Literal restore)
open EvalLexical (select)
variable {s t u : State} {cmd : Cmd} {op : Op} {c : Exit} {x : String} {v : V}
  {p : BlockBindings.Program} {strict : Bool}

def run : Cmd → Work
  | .step method => primitive method
  | .seq a b => follow (run a) (run b)
  | .scope ds body => withinFrame (enter ds) (run body)
  | .handle x body handler => (run body).bind fun prior =>
    match prior.error with
    | none => .done prior
    | some value => withinFrame (catchEntry x value) (run handler)
  | .cleanup body handler => (run body).bind fun prior =>
    (run handler).bind fun last => .done (prior.update last)
  | .call body => (withinFrame capture (run body)).bind fun
    | .normal => .done .normal
    | _ => .blocked "the nested function escaped"

theorem run_eq (cmd s) : effect (run cmd) s = BlockBindings.run cmd s := by
  induction cmd generalizing s with
  | step method => exact primitive_eq method s
  | seq a b left right =>
    rw [run,follow,sequence,left,BlockBindings.run]
    apply continue_eq
    rintro ⟨prior,m⟩
    dsimp only
    cases prior.isNormal with
    | false => rfl
    | true => exact right m
  | scope ds body inner =>
    rw [run,withinFrame_eq,enter_eq,BlockBindings.run]
    dsimp only [Bind.bind,Option.bind]
    rw [inner];rfl
  | handle name body handler first second =>
    rw [run,sequence,first,BlockBindings.run]
    apply continue_eq
    rintro ⟨prior,m⟩
    dsimp only
    cases prior.error with
    | none => rfl
    | some value =>
      dsimp only
      rw [withinFrame_eq,catchEntry_eq]
      dsimp only [Bind.bind,Option.bind]
      rw [second];rfl
  | cleanup body handler first second =>
    rw [run,sequence,first,BlockBindings.run]
    apply continue_eq
    rintro ⟨prior,m⟩
    rw [sequence,second];rfl
  | call body inner =>
    rw [run,sequence,withinFrame_eq,capture_eq,BlockBindings.run]
    cases s.capture with
    | none => rfl
    | some m =>
      dsimp only [Bind.bind,Option.bind]
      rw [inner]
      cases BlockBindings.run body m with
      | none => rfl
      | some pair => obtain ⟨result,_⟩ := pair; cases result <;> rfl

theorem run_iff : Trace (run cmd) s c t ↔ BlockBindings.Exec cmd s c t := by
  rw [Trace,trace_iff,run_eq,BlockBindings.run_iff]

theorem frame (hit : Trace (run cmd) s c t) : BlockBindings.Stable s t :=
  (run_iff.mp hit).frame

theorem allocated {ds} (hit : Trace (run (.scope ds cmd)) s c t) :
    t.env.active = s.env.active ∧ s.env.next + ds.length ≤ t.env.next :=
  ⟨(frame hit).scope,(run_iff.mp hit).scope_supply⟩

theorem cleanup_iff {body handler} : Trace (run (.cleanup body handler)) s c t ↔
    ∃ prior m last, Trace (run body) s prior m ∧ Trace (run handler) m last t ∧
      prior.update last = c := by
  rw [run,bind_iff]
  apply exists_congr
  intro prior; apply exists_congr
  intro m
  constructor
  · rintro ⟨first,rest⟩
    obtain ⟨last,u,second,endPath⟩ := bind_iff.mp rest
    obtain ⟨answer,rfl⟩ := done_iff.mp endPath
    exact ⟨last,first,second,answer⟩
  · rintro ⟨last,first,second,answer⟩
    exact ⟨first,bind_iff.mpr ⟨last,t,second,done_iff.mpr ⟨answer,rfl⟩⟩⟩

end JsProof.Test262.BlockBindingsComposition
