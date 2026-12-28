import Test262TemplateCache

/-!
The captured array is an ordinary dense mutable output, and the template
and raw arrays are frozen. A successful one-element push cannot target
either frozen array. Both the element Set and final length Set preserve
every other object, so the entire template registry remains live.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

theorem readonly {o : Object}
    (frozen : o.own lengthKey = some (Arrays.lengthDesc size false))
    (writable : Arrays.lengthOf o = some (n,true)) : False := by
  rw [Arrays.lengthOf,frozen] at writable
  unfold Arrays.lengthDesc at writable
  dsimp only at writable
  obtain ⟨_,_,impossible⟩ := Assign.map_some writable
  cases impossible

theorem disjoint {h : Store} (live : Live h p i xs)
    (target : h.node j = some o) (writable : Arrays.lengthOf o = some (n,true)) :
    i ≠ j ∧ i+1 ≠ j := by
  constructor
  · intro eq
    rw [← eq,live.template] at target
    cases target
    exact readonly (TemplateValues.Template.length ..).2.1 writable
  · intro eq
    rw [← eq,live.spelling] at target
    cases target
    exact readonly (TemplateValues.Template.length p xs 0).1 writable

theorem put_other {h u : Store} (written : Collect.put h j n v = some u) (ne : i ≠ j) :
    u.node i = h.node i := by
  obtain ⟨_,_,rest⟩ := unpack written
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨_,_,rest⟩ := unpack rest
  cases rest
  exact Heap.node_setNode_other h ne _

theorem length_other {h u : Store} (written : Collect.finish h j n = some u) (ne : i ≠ j) :
    u.node i = h.node i := by
  obtain ⟨_,_,rest⟩ := unpack written
  obtain ⟨_,_,rest⟩ := unpack rest
  cases rest
  exact Heap.node_setNode_other h ne _

theorem pushed {h u : Store} (ok : Append.push h j [v] = some u) :
    ∃ o n t, h.node j = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      Collect.put h j n v = some t ∧ Collect.finish t j (n+1) = some u ∧
      ∀ i, i ≠ j → u.node i = h.node i := by
  obtain ⟨o,node,rest⟩ := unpack ok
  obtain ⟨⟨n,w⟩,size,rest⟩ := unpack rest
  cases w with
  | false => cases rest
  | true =>
    obtain ⟨_,_,rest⟩ := unpack rest
    obtain ⟨t,put,last⟩ := unpack rest
    have complete : Collect.finish t j (n+1) = some u := last
    exact ⟨_,_,_,node,size,put,complete,fun i ne => (length_other complete ne).trans (put_other put ne)⟩

theorem push_advance {w : State} (ok : Append.push w.heap j [v] = some u) :
    Advance w ⟨u,w.cache⟩ := by
  obtain ⟨o,n,t,node,writable,_,_,other⟩ := pushed ok
  apply TemplateCache.preserved_map
  intro k entry _ live
  obtain ⟨cooked,raw⟩ := disjoint live node writable
  exact ⟨(other _ cooked).trans live.template,(other _ raw).trans live.spelling⟩

end JsProof.Test262.TemplateCacheLoop
