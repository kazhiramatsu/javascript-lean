import FlowClassStringMutationSource
import FlowClassOrdinaryTag

/-! Object.prototype.toString consults @@toStringTag on the
    instance. The built-in String method dispatches on its payload. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation.MutationFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allowed allow given found)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open RegExpMatch.AccessFlow (load load_effect)
open StringCreation.CreationFlow (verify verify_effect)
open PrimitiveHome (key)
open StringCalls (remember)

def tagRead (i : ObjectId) (k : Key) (recv : V) : OutcomeCode V :=
  Flow.OrdinaryAccess.get fire i k recv 3

theorem reads : Flow.OrdinaryTag.Reads machine tags tagRead :=
  fun i k recv => Flow.OrdinaryAccess.get_iff fires i k recv 3

def dispatch (i : ObjectId) : V → OutcomeCode V
  | .object 3 => Flow.OrdinaryTag.compile tags tagRead (.object i)
  | .object 15 => StringScripts.StringFlow.dispatch (.object 15) (.object i)
  | _ => .blocked "unsupported toString"

theorem dispatch_effect (i fn h) : effect (dispatch i fn) h = call h i fn := by
  rcases fn with _|j|_ <;> try rfl
  rcases j with _|(_|(_|(_|j))) <;> try rfl
  · exact effect_of_implements (Flow.OrdinaryTag.compiled reads (.object i)) h
  rcases j with _|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|_))))))))))) <;> try rfl
  exact StringScripts.StringFlow.dispatch_effect (.object 15) (.object i) [] h

def stringify (i : ObjectId) : OutcomeCode V :=
  (load i Conversion.toStringKey).bind (dispatch i)

theorem stringify_effect (i h) : effect (stringify i) h = toStringAt h i := by
  rw [stringify,toStringAt]
  apply receiving (load_effect ..)
  exact fun _ _ => dispatch_effect ..

def expected : Expected → Code Values.Text
  | .text s => .done s
  | .name n => .read fun h => fetch (h.extra.read n) fun
    | .primitive (.text s) => .done s
    | _ => .blocked "expected a text binding"

theorem expected_reads (e h) : Flow.Linear.Query.Reads h (expected e) (e.eval h) := by
  cases e with
  | text => rfl
  | name n =>
    rw [Flow.Linear.Query.Reads,expected,effect,Expected.eval]
    cases h.extra.read n with
    | none => rfl
    | some v =>
      rcases v with d|_|_ <;> try rfl
      cases d <;> rfl

end JsProof.Test262.StringMutation.MutationFlow
