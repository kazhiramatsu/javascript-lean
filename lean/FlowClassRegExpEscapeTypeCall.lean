import FlowClassRegExpEscapeTypeArgs

/-! A wrapper can have effects during construction. The TypeError arises
    in the resulting heap and its constructor is read on the new object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeType.TypeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves checked check_effect)
open RegExpEscape (escapeRefs errorRef)
open Flow.UnicodeSchedule (createString creation_iff)
open StringCalls.ArgumentFlow (methods models)

def fault : Code Unit :=
  (allocate error).bind fun i => RegExpMatch.AccessFlow.check (constructorRef i)

theorem fault_iff {t w} : Runs machine fault t () w ↔
    ∃ i, t.allocate error = (i,w) ∧ t.node i = none ∧ w.node i = some error ∧
      (constructorRef i).Read w := by
  rw [fault,Flow.Linear.joined]
  constructor
  · rintro ⟨i,u,add,seen⟩
    obtain ⟨hit,rfl⟩ := (check_effect ..).run.mp seen
    cases add
    exact ⟨_,rfl,t.allocate_fresh error,t.node_allocate error,checked.mp hit⟩
  rintro ⟨i,eq,_,_,read⟩
  exact ⟨i,w,congrArg some eq,(check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩⟩

def row (a : Argument) : Code Unit :=
  (path (errorRef :: escapeRefs)).bind fun _ =>
  (input a).bind fun v =>
  (Flow.PatternEscape.call v).bind fun
  | .typeError => fault
  | _ => .blocked "expected a TypeError"

theorem row_iff {a h w} : Runs machine (row a) h () w ↔ Observed h a w := by
  constructor
  · intro hit
    obtain ⟨_,_,reads,args⟩ := Runs.bind_iff.mp hit
    obtain ⟨refs,rfl⟩ := (path_effect ..).run.mp reads
    obtain ⟨v,t,made,next⟩ := Runs.bind_iff.mp args
    obtain ⟨c,u,call,last⟩ := Runs.bind_iff.mp next
    cases c with
    | typeError =>
      obtain ⟨no,eq⟩ := Flow.PatternEscape.no_coercion.mp call
      subst u
      obtain ⟨_,err⟩ := fault_iff.mp last
      exact ⟨resolves.mp refs,v,t,_,prepared_iff.mp made,no,
        Flow.PatternEscape.invoke_iff.mp call,err⟩
    | _ => cases last
  rintro ⟨refs,v,t,i,prepared,no,_,err⟩
  exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr refs,rfl⟩)
    (.bind (prepared_iff.mpr prepared)
      (.bind (Flow.PatternEscape.no_coercion.mpr ⟨no,rfl⟩)
        (fault_iff.mpr ⟨i,err⟩)))

end JsProof.Test262.RegExpEscapeType.TypeFlow
