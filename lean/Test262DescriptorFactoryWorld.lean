import Test262Descriptor
import ObjectDefineProperties

/-! Descriptor factories are ordinary getter functions, each of which
allocates a fresh closure when ToPropertyDescriptor reads the field.
All other calls delegate to the existing descriptor Script realm.
An unsupported call sets the existing invalid-execution marker. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFactory
open Objects
open DescriptorScripts (Store State Body V)

abbrev Functions := List (ObjectId × Body)
structure World where
  heap : Store
  factories : Functions

def invoke (fs : Functions) : Calls State := fun fn receiver args h =>
  match fs.lookup fn with
  | some body => DescriptorScripts.closure h body
  | none => DescriptorScripts.invoke fn receiver args h

def hooks (fs : Functions) : Objects.Properties.Hooks State :=
  { DescriptorScripts.hooks with call := invoke fs }

def Fresh (h t : Store) (j : ObjectId) (body : Body) : Prop :=
  h.node j = none ∧ (∃ fn, t.node j = some fn) ∧
    DescriptorScripts.functionAt t j = some body ∧
    ∀ i o, h.node i = some o → t.node i = some o

theorem fresh_function (h : Store) (fn : Object) (body : Body) :
    ∃ j t, DescriptorScripts.functionObject h body fn = (.normal (.object j),t) ∧
      Fresh h t j body := by
  refine ⟨_,_,rfl,Heap.allocate_fresh h fn,⟨_,Heap.node_allocate h fn⟩,?_,?_⟩
  · change List.lookup h.nodes.length ((h.nodes.length,body)::h.extra.functions) = some body
    have eq : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
    rw [List.lookup,eq]
  · exact fun _ _ hit => Heap.allocate_preserves hit _

theorem after_prototype {h t : Store} {j body} (p : Object)
    (fresh : Fresh (h.allocate p).2 t j body) : Fresh h t j body := by
  refine ⟨?_,fresh.2.1,fresh.2.2.1,fun i o hit => fresh.2.2.2 i o (Heap.allocate_preserves hit p)⟩
  cases found : h.node j with
  | none => rfl
  | some o =>
    have clash := fresh.1.symm.trans (Heap.allocate_preserves found p)
    cases clash

theorem allocated_pair (h : Store) (p fn : Object) (body : Body) :
    ∃ j t, DescriptorScripts.functionObject (h.allocate p).2 body fn = (.normal (.object j),t) ∧
      Fresh h t j body := by
  obtain ⟨j,t,made,fresh⟩ := fresh_function (h.allocate p).2 fn body
  exact ⟨j,t,made,after_prototype p fresh⟩

theorem closure_fresh (h : Store) (body : Body) :
    ∃ j t, DescriptorScripts.closure h body = (.normal (.object j),t) ∧
      Fresh h t j body := by
  cases body <;> first
    | exact fresh_function h _ _
    | exact allocated_pair h _ _ _

theorem creates {fs : Functions} {fn body} (entry : fs.lookup fn = some body)
    (h : Store) (receiver : V) :
    ∃ j t, invoke fs fn receiver [] h = (.normal (.object j),t) ∧ Fresh h t j body := by
  rw [invoke,entry]
  exact closure_fresh _ _

theorem successive {fs : Functions} {fn body} (entry : fs.lookup fn = some body)
    (h : Store) (receiver : V) :
    ∃ j t k u, invoke fs fn receiver [] h = (.normal (.object j),t) ∧
      invoke fs fn receiver [] t = (.normal (.object k),u) ∧ j ≠ k := by
  obtain ⟨j,t,one,_,⟨f,present⟩,_⟩ := creates entry h receiver
  obtain ⟨k,u,two,fresh,_⟩ := creates entry t receiver
  refine ⟨j,t,k,u,one,two,?_⟩
  intro eq
  cases eq
  cases fresh.symm.trans present

end JsProof.Test262.DescriptorFactory
