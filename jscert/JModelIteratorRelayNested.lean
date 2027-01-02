import JModelIteratorRelayFallback

/-!
For nested reads the logged arguments contain the outer proxy. Create the bound method after forwarding the read and check the post-allocation descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorAuditLog (record record_eq)
open IteratorRelay (innerTarget)

def nested (c : Observer) (i : ObjectId) (k : Key) : Action :=
  .read fun h => insist (decide (innerTarget h i = some c.outer)) <|
    (IteratorTrapVM.capture c c.outer (key "get")).bind fun _ => .read fun t =>
      (record c.log "get" (IteratorRelay.args c t i k)).bind fun _ =>
        (readTarget c i k).bind fun
          | .normal (.object item) =>
            (close item c.outer).bind fun fn => inspect c k (.object fn)
          | _ => .blocked "expected a callable object"

theorem nested_eq (c : Observer) (i : ObjectId) (k : Key) (h : Memory) :
    effect (nested c i k) h = IteratorRelay.nested c h i k := by
  rw [nested,effect,Flow.Linear.test,IteratorRelay.nested]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,IteratorTrapVM.capture_eq]
  apply continue_eq
  rintro ⟨_,t⟩
  dsimp only
  rw [effect,Flow.Linear.resume,record_eq]
  apply continue_eq
  intro u
  rw [sequence,readTarget_eq]
  apply continue_eq
  rintro ⟨out,z⟩
  cases out with
  | normal v =>
    cases v with
    | object item =>
      dsimp only
      rw [sequence,close_eq]
      exact inspect_eq _ _ _ _
    | _ => rfl
  | _ => rfl

theorem ordered (ran : Ends (nested c i k) h answer.1 answer.2) :
    innerTarget h i = some c.outer ∧
      ∃ trapId t u item v fn z,
        Ends (IteratorTrapVM.capture c c.outer (key "get")) h trapId t ∧
        Ends (record c.log "get" (IteratorRelay.args c t i k)) t () u ∧
        Ends (readTarget c i k) u (.normal (.object item)) v ∧
        Ends (close item c.outer) v fn z ∧
        Ends (inspect c k (.object fn)) z answer.1 answer.2 := by
  rw [relation,Flow.Linear.runs_iff,nested_eq] at ran
  obtain ⟨ok,id,t,u,item,v,got,pushed,read,rest⟩ := IteratorRelay.nested_get ran
  refine ⟨ok,id,t,u,item,v,_,_,IteratorTrapVM.captured.mpr got,
    IteratorAuditLog.recorded.mpr pushed,?_,Flow.Linear.trace_iff.mpr (close_eq ..),?_⟩
  · rw [relation,Flow.Linear.runs_iff,readTarget_eq]; exact read
  · rw [relation,Flow.Linear.runs_iff,inspect_eq]; exact rest

def read (s : IteratorRelay.State) (id : ObjectId) (k : Key) : Action :=
  if id = s.graph.proxy then outer s k else nested s.graph.relay id k

theorem read_eq (s : IteratorRelay.State) (id : ObjectId) (k : Key) (h : Memory) :
    effect (read s id k) h = IteratorRelay.read s h id k := by
  rw [read,IteratorRelay.read]
  split
  · exact outer_eq _ _ _
  · exact nested_eq _ _ _ _

end JsProof.JSCert.Registered.IteratorForwarding
