import FlowClassReflectRealm

/-! Call the represented throwing callback and allocate its error on
    the current heap. An unrepresented callback cannot witness the
    success of an assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ReflectAbrupt.AbruptFlow
open Objects
open Objects.Reflection (Action Method)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def fire (f : ObjectId) (_ : V) (_ : List V) : Code Status :=
  .read fun h =>
  if known h f then
    (add {prototype := some errorProto}).bind fun i => .done (.throwValue (.object i))
  else .write {h with extra.invalid := true} (.done .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire calls := by
  intro f receiver args h out t
  rw [Flow.Linear.runs_iff,fire,effect]
  dsimp only [calls]
  cases known h f <;> rfl

def invokeFn (f : ObjectId) (receiver : V) (args : List V) : Code Status :=
  .read fun h => insist (known h f) (fire f receiver args)

theorem invokes : Flow.Reflected.Invokes machine invokeFn invoke := by
  intro f receiver args h out t
  rw [Flow.Linear.runs_iff,invokeFn,effect]
  dsimp only [invoke]
  cases known h f with
  | false => rfl
  | true => exact Flow.Linear.runs_iff.symm.trans (dispatches f receiver args)

def getKey (i : ObjectId) (k : Key) : Code Status :=
  .read fun h =>
  insist (ordinary h i) <|
  let load := Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length
  if k != .symbol primitiveHook then
    (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun
      | some _ => load
      | none => .blocked "missing string conversion method"
  else load

theorem key_effect (i k h) : effect (getKey i k) h = conversion.get h i k := by
  rw [getKey,effect]
  dsimp only [conversion]
  cases ordinary h i with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl]
    cases k != .symbol primitiveHook with
    | false => exact effect_of_implements (Flow.OrdinaryAccess.get_iff dispatches ..) h
    | true =>
      rw [ite_eq_left rfl,sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..)]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases search h i k h.nodes.length with
      | none => rfl
      | some result =>
        cases result with
        | none => rfl
        | some => exact effect_of_implements (Flow.OrdinaryAccess.get_iff dispatches ..) h

def convert : Flow.Coercion.Methods State Empty Empty where
  get := getKey
  callable := conversion.callable
  call f receiver args := match f with
    | .object i => invokeFn i receiver args
    | _ => .blocked "conversion method is not an object"

theorem converts : Flow.Coercion.Models machine convert conversion := by
  constructor
  · intro i k h out t
    rw [Flow.Linear.runs_iff]
    exact (congrArg (fun r => r = some (out,t)) (key_effect i k h)).to_iff
  · exact fun _ _ => rfl
  · intro f receiver args
    cases f with
    | object i => exact invokes i receiver args
    | _ => exact Flow.Effect.Implements.blocked _

end JsProof.Test262.ReflectAbrupt.AbruptFlow
