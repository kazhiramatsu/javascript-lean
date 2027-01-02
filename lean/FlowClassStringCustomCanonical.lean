import FlowClassStringCustomBase

/-! Without a proposed heap each declaration is forced by the allocator. This gives the exact evaluator result, including internal method tables. -/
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

theorem canonical_build_iff {b h i f} :
    Runs machine (build {} b) (fresh h) i f ↔ create h b = some (i,f) := by
  cases b with
  | literal fields =>
    rw [build,Runs.bind_iff,create]
    constructor
    · rintro ⟨id,_,alloc,more⟩
      obtain ⟨t,made,rfl⟩ := heap.frame.mp alloc
      have eq : h.allocate (proto 0) = (id,t) := Option.some.inj (Flow.Linear.runs_iff.mp made)
      obtain ⟨_,_,write,last⟩ := Runs.bind_iff.mp more
      cases last
      cases eq
      exact Assign.bind_some_iff.mpr ⟨_,canonical_members_iff.mp write,rfl⟩
    intro ok
    obtain ⟨_,write,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨_,_,heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr rfl,rfl⟩,
      .bind (canonical_members_iff.mpr write) .done⟩
  | function =>
    rw [build,Runs.bind_iff,create]
    constructor
    · rintro ⟨⟨id,p⟩,_,alloc,done⟩
      obtain ⟨t,first,rfl⟩ := issue_iff.mp alloc
      cases done
      rw [(default_iff (h := h)).mp first]
      rfl
    intro ok
    cases ok
    exact ⟨_,_,issue_iff.mpr ⟨_,default_iff.mpr rfl,rfl⟩,.done⟩
  | instanceValue item =>
    rw [build,Runs.bind_iff,create]
    constructor
    · rintro ⟨⟨fn,target⟩,_,alloc,after⟩
      obtain ⟨t,first,rfl⟩ := issue_iff.mp alloc
      obtain ⟨p,u,g,w,read,write,enter,rfl⟩ := inherit_iff.mp after
      rw [(default_iff (h := h)).mp first]
      exact Assign.bind_some_iff.mpr ⟨(p,u),Strings.Factory.read_iff.mpr read,
        Assign.bind_some_iff.mpr ⟨g,canonical_members_iff.mp write,
          Assign.bind_some_iff.mpr ⟨(i,w),Strings.Factory.enter_iff.mpr enter,rfl⟩⟩⟩
    intro ok
    obtain ⟨⟨p,u⟩,read,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨g,write,last⟩ := Assign.bind_some_iff.mp next
    obtain ⟨⟨_,w⟩,made,done⟩ := Assign.bind_some_iff.mp last
    cases done
    exact ⟨_,_,issue_iff.mpr ⟨_,default_iff.mpr rfl,rfl⟩,
      inherit_iff.mpr ⟨p,u,g,w,Strings.Factory.read_iff.mp read,
        canonical_members_iff.mpr write,Strings.Factory.enter_iff.mp made,rfl⟩⟩

end JsProof.Test262.StringCustom.CustomFlow
