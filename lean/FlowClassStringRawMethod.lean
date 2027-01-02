import FlowClassStringRawTemplate

/-! Use ordinary lookups for the static method, the individual literals and the length. Only the raw operations need numeric length conversion. These hooks are also used by tagged templates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRaw.RawFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open StringCodes.CodesFlow (inputs_iff reference reference_iff inspect inspect_iff)
open PrimitiveHome (key)
open Values (Text)

open StringCalls.ArgumentFlow (base base_models)
open Flow.PatternActions (number number_iff text text_iff)

def methods : Flow.JoinSchedule.Methods State Empty Empty where
  base := {base with
    convert := fun v =>
      Flow.Coercion.transform (number StringCalls.ArgumentFlow.methods StringCalls.ops v) (Outcome.map ArraySearch.truncate)}
  text := text StringCalls.ArgumentFlow.methods StringCalls.ops

theorem models : Flow.JoinSchedule.Models machine methods ops :=
  ⟨⟨base_models.box,base_models.get,base_models.has,fun v =>
      Flow.ObjectEffect.map (number_iff (ops := StringCalls.ops) StringCalls.ArgumentFlow.models v)
        (Outcome.map ArraySearch.truncate)⟩,
    fun v => Flow.PatternActions.text_iff (ops := StringCalls.ops) StringCalls.ArgumentFlow.models v⟩

def resolve : Code Unit :=
  (reference 34 (key "String") 35).bind fun _ => reference 35 Objects.StringRaw.rawKey 40

theorem resolve_iff {h t} :
    Runs machine resolve h () t ↔ Selected h t := by
  rw [resolve,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,first,second⟩
    exact ⟨StringPosition.listed 2 rfl,a,reference_iff.mp first,reference_iff.mp second⟩
  rintro ⟨_,a,first,second⟩
  exact ⟨_,a,reference_iff.mpr first,reference_iff.mpr second⟩

def call (c : Call) : Code (Objects.Completion Text) :=
  resolve.bind fun _ => (evaluate c.receiver).bind fun v =>
  (Flow.Events.compile input c.substitutions).bind fun args =>
    Flow.RawSchedule.invoke methods v args 64

theorem call_iff {c h out t} :
    Runs machine (call c) h out t ↔ Invoked h c (out,t) := by
  rw [call,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,read,rest⟩
    obtain ⟨v,b,ready,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨vs,u,inputs,run⟩ := Runs.bind_iff.mp more
    obtain ⟨work,done,limit⟩ := (Flow.RawSchedule.executed models).mp run
    exact ⟨a,v,b,vs,u,work,resolve_iff.mp read,evaluate_iff.mp ready,inputs_iff.mp inputs,done,limit⟩
  rintro ⟨a,v,b,vs,u,work,read,ready,inputs,done,limit⟩
  exact ⟨_,_,resolve_iff.mpr read,Runs.bind_iff.mpr ⟨_,_,evaluate_iff.mpr ready,
    Runs.bind_iff.mpr ⟨_,_,inputs_iff.mpr inputs,
      (Flow.RawSchedule.executed models).mpr ⟨work,done,limit⟩⟩⟩⟩

end JsProof.Test262.StringRaw.RawFlow
