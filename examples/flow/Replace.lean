import FlowInput

namespace UserProof
open JsProof.Flow
open JsProof.Objects (Object)

abbrev m := FlowInput.program

def property := key "x"

def replace : Contract where
  name := "replace"
  pre := fun h _ args => ∃ i o old v e c,
    args = [.object i,v] ∧ Own m h i o property (.data old true e c)
  post := fun h _ args out after => ∃ i o old v e c,
    args = [.object i,v] ∧ Own m h i o property (.data old true e c) ∧
    out = .ok v ∧ after = updateOwn h i o property (.data v true e c) ∧
    (∀ j, j ≠ i → after.node j = h.node j) ∧
    ∃ changed : Object, after.node i = some changed ∧
      changed.own property = some (.data v true e c) ∧
      (∀ q, q ≠ property → changed.own q = o.own q) ∧
      changed.prototype = o.prototype ∧ changed.extensible = o.extensible

def contracts : Contracts := [replace]

theorem checked : Verified m contracts := by
  refine ⟨(by intro h; cases h), (by decide +kernel), .cons ⟨rfl,?_,?_⟩ .nil⟩
  · have keyOK : property.Valid :=
      (JsProof.Values.Datum.wellFormed_iff (.text [120])).mp rfl
    obtain ⟨h,i,o,ext,ref,hit⟩ := Own.witness m property (.fresh .undef) keyOK trivial
    refine ⟨h,.undef,[.object i,.undef],⟨.inr ext,trivial,?_⟩,i,o,.undef,.undef,true,true,rfl,hit⟩
    intro v mem
    cases mem with
    | head => exact ref
    | tail _ mem => cases List.mem_singleton.mp mem; trivial
  · rintro h r _ ⟨i,o,old,v,e,c,rfl,hit⟩
    let s : World := ⟨h,[Env.params ["box","value"] [.object i,v]],r⟩
    let d := JsProof.Objects.Descriptor.data v true e c
    let t := {s with heap := updateOwn h i o property d}
    have set : Runs (guarded m contracts) (Act.writeAt m i property v) s (.ok v) t :=
      Own.write (s := s) hit v
    have get : Runs (guarded m contracts) (Act.readAt m i property) t (.ok v) t :=
      Own.read (s := t) (hit.after d)
    apply wp.statement (t := t)
    · exact Runs.discard (Runs.assignMember (u := s) (z := s) (.localValue rfl)
        (.localValue rfl) set)
    have frame := hit.frame d
    refine ⟨.ok v,t,Runs.returned ?_,i,o,old,v,e,c,rfl,hit,rfl,rfl,frame.1,
      _,(hit.after d).node,(hit.after d).field,frame.2.1,frame.2.2.1,frame.2.2.2.1⟩
    exact Runs.member (.localValue rfl) get

end UserProof
