import FlowClassStringMutationSource
import FlowClassStringCodeAliasCapture

/-! Assignments resolve the receiver before evaluating the right
    side. Deletion acts on the current prototype, not a saved alias. -/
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

def right : Right → Code V
  | .literal s => .done (.primitive (.text s))
  | .toString => load 0 Conversion.toStringKey

theorem right_effect (x h) : effect (right x) h = rhs h x := by
  cases x with
  | literal => rfl
  | toString => exact load_effect ..

def put (p : Source) (k : Key) (x : Right) : Code Unit :=
  (requireObject p).bind fun i => (right x).bind (assign i k)

theorem put_iff {p k x h t} : Flow.Runs machine (put p k x) h () t ↔ Wrote h p k x t := by
  rw [put,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨i,u,base,tail⟩
    obtain ⟨v,w,got,done⟩ := Flow.Linear.joined.mp tail
    exact ⟨i,u,v,w,object_iff.mp base,(right_effect ..).symm.trans got,assign_iff.mp done⟩
  rintro ⟨i,u,v,w,base,got,done⟩
  exact ⟨i,u,object_iff.mpr base,Flow.Linear.joined.mpr
    ⟨v,w,(right_effect ..).trans got,assign_iff.mpr done⟩⟩

def erase : Code Unit :=
  (requireObject .prototype).bind fun i => StringCodeAlias.AliasFlow.erase i Conversion.toStringKey

theorem erase_iff {h t} : Flow.Runs machine erase h () t ↔ Removed h t := by
  rw [erase,Flow.Runs.bind_iff]
  exact ⟨fun ⟨i,u,base,done⟩ =>
    ⟨i,u,object_iff.mp base,StringCodeAlias.AliasFlow.erase_iff.mp done⟩,
    fun ⟨i,u,base,done⟩ =>
    ⟨i,u,object_iff.mpr base,StringCodeAlias.AliasFlow.erase_iff.mpr done⟩⟩

def capture : Code V := (requireObject .prototype).bind fun i => load i (key "constructor")

theorem capture_effect (h) : effect capture h = aliasValue h := by
  rw [capture,requireObject,aliasValue,sequence,sequence,resolve_effect]
  cases reference h .prototype with
  | none => rfl
  | some r =>
    rcases r with ⟨(_|i|_),t⟩ <;> try rfl
    exact load_effect i (key "constructor") t

end JsProof.Test262.StringMutation.MutationFlow
