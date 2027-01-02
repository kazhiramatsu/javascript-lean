import FlowFunctionAccessThrow

/-!
Own descriptor and hasOwn probes only consult the receiver. The in
probe walks prototypes without calling a getter. A for-in walk visits
the actual keys and descriptors and must emit no keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAccessComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Key Heap Calls)
open GeneratorMeta (V key flag num)
open FunctionAccess (Mode Layout Store Field Subject Log Test Query realm property
  receiver invoke readEvent writeEvent outcome)
open AnnexIteration (fire models read_eq)
variable {A B S : Type} {h t u : Store} {k : Field} {a : Layout} {f : Subject}
  {log : Log} {x : V} {p : FunctionAccess.Program} {m : Mode} {strict : Bool}

def query (k : Field) (q : Query) : Code Store V :=
  .read fun h => fetch (h.node 6) fun o =>
    match q with
    | .descriptor =>
      match o.own (property k) with
      | none => .done .undef
      | some _ => .blocked "unexpected own property"
    | .own => .done (flag (o.own (property k)).isSome)
    | .chain => (Flow.OrdinaryAccess.lookup 6 (property k) 2).bind fun hit =>
      .done (flag hit.isSome)

theorem query_eq (k q h) : effect (query k q) h =
    (FunctionAccess.query h k q).map fun v => (v,h) := by
  rw [query,effect,Flow.Linear.lookup,FunctionAccess.query]
  cases h.node 6 with
  | none => rfl
  | some o =>
    cases q with
    | own => rfl
    | descriptor =>
      dsimp only [Bind.bind,Option.bind]
      cases o.own (property k) <;> rfl
    | chain =>
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,implementation_eq (Flow.OrdinaryAccess.lookup_iff ..)]
      cases Objects.search h 6 (property k) 2 <;> rfl

theorem silent (a f log k q) :
    Trace (query k q) (realm a f log) (FunctionAccess.observation q) (realm a f log) := by
  rw [Trace,trace_iff,query_eq,FunctionAccess.inspect_value]; rfl

abbrev keep : Flow.ForInLoop.Actions Log := fun _ => .done ()

theorem keep_models : Flow.ForInLoop.Models keep Objects.ForIn.still :=
  fun _ _ => rfl

def enumerate : V → Code Store Unit
  | .object i =>
    (Flow.ForInLoop.walk keep 12 (Objects.ForIn.start i)).bind fun
      | [] => .done ()
      | _ => .blocked "enumerable name"
  | _ => .blocked "only objects supported"

theorem enumerate_eq (v h) :
    store (enumerate v) h = FunctionAccess.enumerate h v := by
  cases v with
  | object i =>
    rw [enumerate,store_bind,Flow.ForInLoop.walk_effect keep_models,FunctionAccess.enumerate]
    apply continue_eq;rintro ⟨names,t⟩; cases names <;> rfl
  | _ => rfl

theorem no_keys (a f log) :
    Trace (enumerate receiver) (realm a f log) () (realm a f log) ∧
    ∀ name, ¬Objects.ForIn.Visible (realm a f log) (some 6) name := by
  refine ⟨?_,(FunctionAccess.hidden_keys ..).2⟩
  rw [Trace,store_trace,enumerate_eq]
  change (Objects.ForIn.run Objects.ForIn.still 12 (realm a f log) (Objects.ForIn.start 6) >>= _) = _
  rw [FunctionAccess.empty_walk];rfl

def exercise (k : Field) : FunctionAccess.Test → Code Store Unit
  | .read => getCaught k
  | .write n => setCaught k (num n)
  | .enumerate inCall =>
    enumerate (if inCall then FunctionAccess.exercise.bindThis receiver else receiver)

theorem exercise_eq (k test h) : store (exercise k test) h = FunctionAccess.exercise h k test := by
  cases test with
  | read => exact getCaught_eq ..
  | write => exact setCaught_eq ..
  | enumerate => exact enumerate_eq ..

end JsProof.Test262.FunctionAccessComposition
