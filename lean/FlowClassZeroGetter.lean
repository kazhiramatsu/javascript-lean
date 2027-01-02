import FlowClassZeroSupply

/-! Getting entry zero first disables future writes to lastIndex or installs a throwing valueOf there. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

def alter (i : ObjectId) : Effect → Code Unit
  | .disable =>
    (RegExpMatch.AccessFlow.path RegExpAttributes.method).bind fun _ => protect i
  | .poison =>
    (attachPlan Conversion.valueOfKey).bind fun obj => assign i lastKey (.object obj)

theorem alter_effect (i e h) : effect (alter i e) h = (mutate i h e).map receipt := by
  cases e with
  | disable =>
    rw [alter,(path_effect ..).thenDo,mutate]
    cases RegExpMatch.resolve h RegExpAttributes.method with
    | false => rfl
    | true => exact protect_effect i h
  | poison =>
    rw [alter,sequence,attach_effect,mutate]
    exact assign_effect ..

theorem altered : Runs machine (alter i e) h () t ↔ Mutated i h e t := by
  rw [Flow.Linear.Commands.exact_run (alter_effect ..)]
  refine ⟨mutated,?_⟩
  intro seen
  cases seen with
  | disable found locked =>
    rw [mutate,ite_eq_left (resolves.mpr found),locked_iff.mpr locked]
  | poison attached assignedTo =>
    rw [mutate,attached]
    exact assigned.mpr assignedTo

def getResult (i : ObjectId) (e : Effect) : OutcomeCode V :=
  (alter i e).bind fun _ =>
    .read fun h => fetch (localVar h captured) fun v => .done (.normal v)

theorem result_effect (i e h) : effect (getResult i e) h = access i e h := by
  rw [getResult,sequence,alter_effect,access]
  cases mutate i h e with
  | none => rfl
  | some u =>
    dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
    rw [effect,Flow.Linear.lookup]
    cases localVar u captured <;> rfl

end JsProof.Test262.RegExpZero.ZeroFlow
