import FlowClassExecMessage

/-! Dynamic exec dispatch uses the post-installation getter scope and
    function identity. This script fragment supplies no builtin fallback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.ActionFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms effect sequence)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringFlags (Realm Scope)
open RegExpMatch.AccessFlow (load reads assign assigned assign_effect)
open RegExpIterator (globalId initial)
open RegExpWord (generatorId)
open RegExpExec (execKey)
open PrimitiveHome (key)
variable {A : Type} {r u : Realm} {h t : World} {x : Input} {b : Change A} {y : Handler A}

variable {port : Port A} {f : Callback A}

def table (y : Handler A) (port : Port A) : Flow.PatternProtocol.Methods State Empty Empty :=
  ⟨⟨StringScripts.StringFlow.get,callable y.method,invoke y.method port⟩,
    StringFlags.FlagFlow.handler y.realm.scope,fun _ _ => .blocked "no builtin"⟩

theorem models (ok : Implements port f) (y) :
    Flow.PatternProtocol.Models machine (table y port) (operations y f) := by
  refine ⟨⟨StringScripts.StringFlow.models.get,fun _ _ => rfl,?_⟩,
    StringFlags.FlagFlow.handles _,fun _ _ => Flow.Effect.Implements.blocked _⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff]
  change effect (invoke y.method port fn recv args) h = _ ↔ _
  rw [invoke_effect ok]
  rfl

theorem calls_handler (ok : Implements port f) {id body}
    (installed : y.method = some (id,body)) (i : ObjectId) (s : Text) :
    effect ((table y port).conversion.call (.object id) (.object i) [.primitive (.text s)]) h =
      f body h i s := by
  dsimp only [table]
  rw [installed,invoke,ite_eq_left rfl]
  exact ok ..

end JsProof.Test262.RegExpActions.ActionFlow
