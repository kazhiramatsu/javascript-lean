import FlowIndexedRead
import FlowLinearOptional
import FlowTypedPresenceAttach
import Test262ArrayHas

/-! The has trap searches the retained target and prepends the exact
property key to the log. Check the trap, receiver, target, arity and
key before touching the log, including on symbol keys. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHasComposition
open ArrayHas
open GeneratorMeta (V flag num key)
open IteratorCells.Id (source arrayCtor arrayProto)
open Objects (Heap ObjectId Key)
open Objects.Assign (lengthKey indexKey)
open Objects.Iteration
open Flow.Linear (Code effect machine require fetch)
variable {p : ArrayHas.Program} {h t : Memory} {k : Key}

def method (i : ObjectId) : Code Memory (Objects.Completion (Option ObjectId)) :=
  require (i = handler) <|
    (Flow.IndexedRead.check handler hasKey (.object trap)).bind fun _ =>
      .done (.normal (some trap))

theorem method_iff (i : ObjectId) :
    Flow.Effect.Implements machine (method i) (fun s => ArrayHas.lookup s i) := by
  intro s out u
  dsimp only [method,ArrayHas.lookup,require]
  by_cases right : i = handler
  · rw [ite_eq_left right,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,t,read,last⟩
      obtain ⟨got,rfl⟩ := Flow.IndexedRead.check_iff.mp read
      cases last
      exact ite_eq_left ⟨right,got⟩
    · split
      · next ok =>
          intro done; cases done
          exact ⟨(),_,Flow.IndexedRead.check_iff.mpr ⟨ok.2,rfl⟩,.done⟩
      · intro no; cases no
  · rw [ite_eq_right right,ite_eq_right (fun ok => right ok.1)]
    exact Flow.Effect.Implements.blocked _

def answer (k : Key) : Code Memory (Objects.Completion V) :=
  .read fun s =>
    (Flow.OrdinaryAccess.lookup arrayProto k s.nodes.length).bind fun hit =>
      .write (ArrayHas.append s k) (.done (.normal (flag hit.isSome)))

theorem answer_effect (k : Key) (s : Memory) :
    effect (answer k) s = member s k := by
  rw [answer,effect,Flow.Linear.sequence,Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.lookup_iff _ _ _),member]
  cases Objects.search s arrayProto k s.nodes.length <;> rfl

def call (fn : ObjectId) (self : V) : List V → Code Memory (Objects.Completion V)
  | [.object target,v] =>
    Flow.Linear.insist (decide (fn = trap ∧ self = .object handler ∧ target = arrayProto)) <|
      fetch (readKey v) answer
  | _ => .blocked "unexpected has arguments"

theorem call_effect (fn : ObjectId) (self : V) (args : List V) (s : Memory) :
    effect (call fn self args) s = invoke s fn self args := by
  cases args with
  | nil => rfl
  | cons t args =>
    cases t with
    | object target =>
      cases args with
      | nil => rfl
      | cons v tail =>
        cases tail with
        | cons => rfl
        | nil =>
          rw [call,invoke,Flow.Linear.test]
          apply Flow.Linear.continue_eq
          intro _
          exact Flow.Linear.lookup_eq (fun k => answer_effect k s)
    | _ => rfl

def methods : Flow.ProxyPresence.Methods Events Empty Empty := ⟨method,call⟩

theorem trap_models : Flow.ProxyPresence.Models machine methods hooks := by
  refine ⟨method_iff,?_⟩
  intro fn self args s out u
  rw [Flow.Linear.runs_iff,methods,call_effect]
  rfl

end JsProof.Test262.ArrayHasComposition
