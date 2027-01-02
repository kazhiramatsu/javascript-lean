import FlowClassStringCustomDefine

/-! Every installation in the strengthened relation follows the concrete allocator. Its method table and post-state agree with execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

theorem members_iff {mode i xs f t} :
    Runs machine (members mode i xs []) f () t ↔ Installed mode i f xs t := by
  induction xs generalizing f with
  | nil =>
    constructor
    · intro run
      cases run
      exact .done
    intro ok
    cases ok
    exact .done
  | cons x xs ih =>
    constructor
    · intro run
      obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp run
      obtain ⟨_,_,_,_,alloc,write,rfl⟩ := field_iff.mp first
      exact .step (StringOverride.declared (default_iff.mp alloc)) write (ih.mp last)
    intro ok
    cases ok with
    | step alloc write tail =>
      exact .bind (field_iff.mpr ⟨_,_,_,_,default_iff.mpr alloc.2,write,rfl⟩) (ih.mpr tail)

theorem canonical_members_iff {mode i xs f t} :
    Runs machine (members mode i xs []) f () t ↔ install mode i f xs = some t := by
  induction xs generalizing f with
  | nil =>
    constructor
    · intro ok; cases ok; rfl
    intro ok; cases ok; exact .done
  | cons x xs ih =>
    rw [members,Runs.bind_iff,install]
    constructor
    · rintro ⟨_,_,one,rest⟩
      obtain ⟨fn,p,h,u,alloc,write,rfl⟩ := field_iff.mp one
      rw [default_iff.mp alloc]
      exact Assign.bind_some_iff.mpr ⟨u,Strings.Member.write_iff.mpr write,ih.mp rest⟩
    intro ok
    obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp ok
    exact ⟨(),_,field_iff.mpr ⟨_,_,_,u,default_iff.mpr rfl,Strings.Member.write_iff.mp write,rfl⟩,
      ih.mpr rest⟩

end JsProof.Test262.StringCustom.CustomFlow
