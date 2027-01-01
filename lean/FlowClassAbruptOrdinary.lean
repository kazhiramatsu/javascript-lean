import FlowClassAbruptEvents

/-!
OrdinaryToPrimitive uses the ES5 DefaultValue order for a string hint.
As in JSCert's default_value_sub rules each lookup uses the last heap.
Skip an uncallable candidate or an object result, but propagate an error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

def method (id : ObjectId) (key : Method) (k : JSVal → Step) : Step :=
  fetch (fun h => Objects.search h id key.key h.nodes.length) fun
    | none => k .undef
    | some ⟨_,.data v ..⟩ => k v
    | some ⟨_,.accessor ..⟩ => .blocked "unsupported computed-name accessor"

theorem method_iff (id : ObjectId) (key : Method) {k : JSVal → Step} {g : JSVal → Option Evaluation}
    {h t : Store} {out : Reply}
    (tail : ∀ x, Runs machine (k x) h out t ↔ g x = some (out.atHeap t)) :
    Runs machine (method id key k) h out t ↔
      (getMethodValue h id key).bind g = some (out.atHeap t) := by
  dsimp only [method,fetch,getMethodValue]
  rw [Runs.read_iff]
  cases Objects.search h id key.key h.nodes.length with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some result =>
    cases result with
    | none => exact tail _
    | some hit =>
      obtain ⟨_,d⟩ := hit
      cases d with
      | data => exact tail _
      | accessor => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

def ordinaryResult (rest : Step) : JSVal → Step
  | .object _ => rest
  | v => returning v

theorem ordinaryResult_iff {op : Step} {f : Meaning} (run : Models op f) (v : JSVal) :
    Models (ordinaryResult op v) (fun h => match v with
      | .object _ => f h
      | _ => some (KeyAbrupt.returning h v)) := by
  intro h out t
  cases v with
  | object => exact run
  | _ => exact normal _

theorem followed {k : JSVal → Step} {g : JSVal → Meaning}
    (events : List Event) (scope : Scope) (f receiver : JSVal) (args : List JSVal)
    (tail : ∀ x, Models (k x) (g x)) :
    Models (record events (follow (call scope f receiver args) k))
      (fun h => do
        let applied ← KeyAbrupt.call scope h f receiver args
        let result ← applied.continue g
        return result.record events) := by
  intro h out t
  rw [record_iff events (follow_iff (call_iff scope f receiver args) tail)]
  dsimp only
  cases KeyAbrupt.call scope h f receiver args <;> rfl

def ordinary (scope : Scope) (id : ObjectId) : List Method → Step
  | [] => typeError
  | key :: keys =>
    method id key fun fn =>
    record [.read id key]
      (if (scope.callable fn).isSome then
        follow (call scope fn (.object id) []) (ordinaryResult (ordinary scope id keys))
       else ordinary scope id keys)

theorem ordinary_iff (scope : Scope) (id : ObjectId) (keys : List Method) :
    Models (ordinary scope id keys) (KeyAbrupt.ordinary scope id keys) := by
  induction keys with
  | nil => exact failed
  | cons key keys ih =>
    intro h out t
    rw [ordinary,KeyAbrupt.ordinary]
    refine method_iff id key ?_
    intro fn
    cases (scope.callable fn).isSome with
    | true =>
      exact followed [.read id key] scope fn (.object id) []
        (k := ordinaryResult (ordinary scope id keys))
        (g := fun v w => match v with
          | .object _ => KeyAbrupt.ordinary scope id keys w
          | _ => some (KeyAbrupt.returning w v))
        (ordinaryResult_iff ih)
    | false => exact record_iff _ ih

end JsProof.Test262.Classes.KeyAbruptFlow
