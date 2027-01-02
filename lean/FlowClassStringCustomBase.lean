import FlowClassStringCustomInit

/-! The same allocator runs for both direct and inherited constructions. -/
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

theorem build_iff {b h i f} :
    Runs machine (build {} b) (fresh h) i f ↔ Created h b i f := by
  constructor
  · intro run
    cases b with
    | literal fields =>
      obtain ⟨id,_,alloc,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨t,made,rfl⟩ := heap.frame.mp alloc
      have eq : h.allocate (proto 0) = (id,t) := Option.some.inj (Flow.Linear.runs_iff.mp made)
      obtain ⟨_,_,write,done⟩ := Runs.bind_iff.mp rest
      cases done
      cases eq
      exact .literal rfl (h.allocate_fresh (proto 0)) (members_iff.mp write)
    | function =>
      obtain ⟨⟨fn,p⟩,_,alloc,done⟩ := Runs.bind_iff.mp run
      obtain ⟨t,first,rfl⟩ := issue_iff.mp alloc
      cases done
      exact .function (StringOverride.declared (default_iff.mp first))
    | instanceValue item =>
      obtain ⟨⟨fn,target⟩,_,alloc,after⟩ := Runs.bind_iff.mp run
      obtain ⟨t,first,rfl⟩ := issue_iff.mp alloc
      obtain ⟨p,u,g,w,read,write,enter,rfl⟩ := inherit_iff.mp after
      exact .instanceValue (StringOverride.declared (default_iff.mp first)) read (members_iff.mp write) enter
  intro ok
  cases ok with
  | literal alloc _ installed =>
    cases alloc
    exact .bind (heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr rfl,rfl⟩)
      (.bind (members_iff.mpr installed) .done)
  | function decl =>
    exact .bind (issue_iff.mpr ⟨_,default_iff.mpr decl.2,rfl⟩) .done
  | instanceValue decl read inst enter =>
    exact .bind (issue_iff.mpr ⟨_,default_iff.mpr decl.2,rfl⟩)
      (inherit_iff.mpr ⟨_,_,_,_,read,members_iff.mpr inst,enter,rfl⟩)

end JsProof.Test262.StringCustom.CustomFlow
