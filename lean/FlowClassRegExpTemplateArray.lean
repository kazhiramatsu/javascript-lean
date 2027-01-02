import FlowClassRegExpTemplateCheck
import FlowClassIndexedLoop

/-! Build the flag array and acquire its iterator and next links before
    exposing the private cursor. These two reads happen in different heaps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)
open Objects.Iteration
open RegExpDot (owner layout)
open StringScripts (proto)
open Flow.IndexedLoop (walk)

def acquire (fs : List Text) : Code ObjectId :=
  fetch (dense fs) fun o =>
    (allocate o).bind fun i =>
      (RegExpMatch.AccessFlow.check (method i)).bind fun _ =>
        (allocate (proto owner)).bind fun j =>
          (RegExpMatch.AccessFlow.check (following j)).bind fun _ => .done i

theorem acquire_iff {fs h i u} :
    Runs machine (acquire fs) h i u ↔
    ∃ o t j, dense fs = some o ∧ h.allocate o = (i,t) ∧ (method i).Read t ∧
      t.allocate (proto owner) = (j,u) ∧ (following j).Read u := by
  rw [acquire]
  constructor
  · intro ran
    cases list : dense fs with
    | none => rw [list,fetch] at ran; cases ran
    | some o =>
      rw [list,fetch] at ran
      obtain ⟨id,t,made,c1⟩ := Flow.Linear.joined.mp ran
      obtain ⟨_,_,first,c2⟩ := Runs.bind_iff.mp c1
      obtain ⟨read,rfl⟩ := (check_effect ..).run.mp first
      obtain ⟨j,v,fresh,c3⟩ := Flow.Linear.joined.mp c2
      obtain ⟨_,_,second,done⟩ := Runs.bind_iff.mp c3
      obtain ⟨called,rfl⟩ := (check_effect ..).run.mp second
      cases done
      exact ⟨_,_,_,rfl,Option.some.inj made,RegExpMatch.AccessFlow.checked.mp read,Option.some.inj fresh,RegExpMatch.AccessFlow.checked.mp called⟩
  rintro ⟨o,t,j,list,made,read,second,next⟩
  rw [list,fetch]
  exact Flow.Linear.joined.mpr ⟨_,_,congrArg some made,
    .bind ((check_effect ..).run.mpr ⟨RegExpMatch.AccessFlow.checked.mpr read,rfl⟩)
      (Flow.Linear.joined.mpr ⟨_,_,congrArg some second,
        .bind ((check_effect ..).run.mpr ⟨RegExpMatch.AccessFlow.checked.mpr next,rfl⟩) .done⟩)⟩

theorem acquired {fs h w} :
    (∃ i u, Runs machine (acquire fs) h i u ∧ w = Indexed.start u i .value) ↔ Began fs h w := by
  constructor
  · rintro ⟨_,_,ran,rfl⟩
    obtain ⟨o,t,j,items,made,read,next,look⟩ := acquire_iff.mp ran
    exact ⟨_,_,_,_,_,items,made,by have k := h.allocate_fresh o; rw [made] at k; exact k,
      read,next,by have k := t.allocate_fresh (proto owner); rw [next] at k; exact k,look,rfl⟩
  rintro ⟨_,_,_,_,_,items,made,_,read,next,_,look,rfl⟩
  exact ⟨_,_,acquire_iff.mpr ⟨_,_,_,items,made,read,next,look⟩,rfl⟩

end JsProof.Test262.RegExpTemplate.TemplateFlow
