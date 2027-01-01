import FlowClassTagCallback

/-! Resolve handler.get through ordinary access. Both missing
    and null traps forward to the target. A present non-callable
    trap throws. Invalid reads cannot commit a successful script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def plain (id : ObjectId) (k : Key) (recv : V) : Code Answer :=
  .read fun h => Flow.OrdinaryAccess.get fire id k recv h.nodes.length

theorem plain_effect (id k recv h) :
    effect (plain id k recv) h = Objects.get call h id k recv h.nodes.length := by
  rw [plain,effect,effect_of_implements (Flow.OrdinaryAccess.get_iff dispatch ..)]

abbrev MethodAnswer := Objects.Completion (Option ObjectId)

def method : V → Code MethodAnswer
  | .primitive .undef | .primitive .null => .done (.normal none)
  | .object fn => .read fun h =>
    if callable h fn then .done (.normal (some fn)) else .done .typeError
  | _ => .done .typeError

def lookupMethod (id : ObjectId) : Code MethodAnswer :=
  Flow.Linear.onBlocked
    (Flow.ObjectEffect.next (plain id (key "get") (.object id)) method) invalidPlan

theorem lookup_effect (id h) :
    effect (lookupMethod id) h = some (trap h id .read) := by
  rw [lookupMethod,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,
    Flow.ObjectEffect.next,sequence,plain_effect,trap]
  cases Objects.get call h id (key "get") (.object id) h.nodes.length with
  | none => rfl
  | some pair =>
    rcases pair with ⟨res,t⟩
    cases res with
    | normal v =>
      cases v with
      | primitive p => cases p <;> rfl
      | object fn =>
        dsimp only [Flow.ObjectEffect.continueWith,method,effect,
          Option.bind_eq_bind,Option.bind_some]
        cases callable t fn <;> rfl
      | symbol => rfl
    | _ => rfl

def reader : Flow.ProxyEffect.Reader State Empty Empty where
  lookup := lookupMethod
  fire := fire
  trap fn handler target k recv :=
    fire fn (.object handler) [.object target,keyValue k,recv]

theorem models : Flow.ProxyEffect.Models machine reader hooks call where
  lookup := by
    intro i h r t
    rw [Flow.Linear.runs_iff]
    change effect (lookupMethod i) h = some (r,t) ↔ _
    rw [lookup_effect]
    rfl
  fire := dispatch
  trap := fun fn handler target k recv =>
    dispatch fn (.object handler) [.object target,keyValue k,recv]

theorem reads : Flow.OrdinaryTag.Reads machine ops (reader.dispatch link) :=
  fun i k recv => Flow.ProxyEffect.layered models i k recv

theorem read_effect (id k v h) :
    effect (reader.dispatch link id k v) h = ops.get h id k v :=
  effect_of_implements (reads id k v) h

end JsProof.Test262.ObjectTag.TagFlow
