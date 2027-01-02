import JModelAsyncConstructor
import FlowGeneratorMetaCommand

/-!
The ordinary metadata instructions reuse the established command evaluator.
A dynamic build first creates the function and only then binds the actual
allocated identity. Changes without a probe produce no observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncCommands
open Flow.Linear AsyncMachine Test262
open Test262.GeneratorMeta (World)
open Test262.AsyncFactory (Change Destination Instruction Event)

def write (c : Change) : Code World Unit :=
  match c with
  | .define name args =>
    (emit fun h => AsyncFactory.allocate h AsyncFactory.base name args.length).bind fun id =>
      AsyncMachine.modify fun t => t.bind name (.object id)
  | .viaLiteral name => AsyncMachine.modify fun h => AsyncFactory.literal h name
  | .viaPrototype =>
    (emit fun h => AsyncFactory.allocate h AsyncFactory.base "" 0).bind fun id =>
    (observe fun h => h.parent id).bind fun parent =>
      AsyncMachine.modify fun t => t.bind "AsyncFunctionPrototype" parent
  | .build dst op args =>
    (Flow.Plan.action (fun h => AsyncFactory.create h op args) "unsupported function body").bind
      fun id => AsyncMachine.modify fun t => dst.bind t (.object id)
  | .extend p x => AsyncMachine.modify fun h => AsyncFactory.extend h p (.primitive x)

theorem write_eq (c : Change) (s : World) :
    effect (write c) s = (c.run s).map (fun t => ((),t)) := by
  have set (f : World → Option World) (h : World) :
      effect (AsyncMachine.modify f) h = (f h).map (fun t => ((),t)) := by
    rw [AsyncMachine.modify,effect,Flow.Linear.lookup]
    cases f h <;> rfl
  cases c with
  | define name args =>
    rw [write,sequence,emit_effect,Change.run]
    dsimp only [Option.bind_eq_bind,Option.bind]
    exact set _ _
  | viaLiteral | extend => exact set _ _
  | viaPrototype =>
    rw [write,sequence,emit_effect,Change.run]
    generalize AsyncFactory.allocate s AsyncFactory.base "" 0 = p
    obtain ⟨i,t⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,observe,effect,Flow.Linear.lookup]
    cases t.parent i with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind,effect]
      exact set _ _
  | build dst op args =>
    rw [write,sequence,Flow.Linear.action,Change.run]
    cases AsyncFactory.create s op args with
    | none => rfl
    | some p =>
      cases p
      dsimp only [Option.bind_eq_bind,Option.bind]
      exact set _ _

theorem destination {dst : Destination} {op : AsyncConstruct.Entry} {args : List Values.Datum}
    {s u : World} : Ends (write (.build dst op args)) s () u ↔
    ∃ id t, AsyncFactory.create s op args = some (id,t) ∧ dst.bind t (.object id) = some u := by
  rw [write,AsyncMachine.bind]
  exact exists_congr fun _ => exists_congr fun _ => and_congr action_iff modify_iff

def one : Instruction → Code World (List Event)
  | .core c => (GeneratorMetaComposition.command c).bind fun es => .done (es.map Event.core)
  | .change c => (write c).bind fun _ => .done []
  | .query q =>
    (Flow.Plan.action (fun h => q.run h) "failed async function probe").bind fun e => .done [e]

theorem one_eq (op : Instruction) (s : World) :
    effect (one op) s = AsyncFactory.step s op := by
  cases op with
  | core c =>
    rw [one,sequence,GeneratorMetaComposition.command_eq,AsyncFactory.step]
    cases GeneratorMeta.step s c with
    | none => rfl
    | some p => cases p; rfl
  | change c =>
    rw [one,sequence,write_eq,AsyncFactory.step]
    cases c.run s <;> rfl
  | query q =>
    rw [one,sequence,Flow.Linear.action,AsyncFactory.step]
    cases q.run s with
    | none => rfl
    | some p => cases p; rfl

def program (ops : List Instruction) := Flow.Batches.compile one ops

theorem program_eq (ops : List Instruction) (s : World) :
    effect (program ops) s = AsyncFactory.execute s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [program,Flow.Batches.compile,sequence,one_eq,AsyncFactory.execute]
    cases AsyncFactory.step s op with
    | none => rfl
    | some p =>
      obtain ⟨head,t⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [sequence]
      unfold program at ih
      rw [ih]
      cases AsyncFactory.execute t ops with
      | none => rfl
      | some p => cases p; rfl

variable {s t : World} {ops tail : List Instruction} {es : List Event}

theorem ran : Ends (program ops) s es t ↔ AsyncFactory.Ran s ops (es,t) := by
  rw [relation,runs_iff,program_eq,AsyncFactory.execute_iff]

theorem append : Ends (program (ops ++ tail)) s es t ↔
    ∃ a u b, Ends (program ops) s a u ∧ Ends (program tail) u b t ∧ es = a ++ b :=
  Flow.Batches.trace_append

theorem observed (h : Ends (program ops) s es t) :
    es.length = (ops.filter Instruction.observes).length := (ran.mp h).count

end JsProof.JSCert.Registered.AsyncCommands
