import Test262StringReplaceConstructRealm

/-! Direct Function call. Resolve the global, evaluate and convert
the parameters and body, check the host and grammar, resolve the
constructor prototype, and allocate the function/prototype pair. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (functionPrototype)
open JsProof.Test262.DynamicFunction (Host)

def functionNode (i : ObjectId) := GeneratorMeta.fn functionPrototype "anonymous" 0
  [GeneratorMeta.link (i+1) true]

def prototypeNode := StringReplacePlain.parent

def allocate (h : World) : ObjectId × World :=
  let i := h.nodes.length
  (i,((h.allocate (functionNode i)).2.allocate (prototypeNode i)).2)

def Allocated (h : World) (i : ObjectId) (t : World) :=
  h.node i = none ∧ t.node i = some (functionNode i) ∧ t.node (i+1) = some (prototypeNode i)

theorem allocated (h : World) : Allocated h (allocate h).1 (allocate h).2 := by
  let fn := functionNode h.nodes.length
  let obj := prototypeNode h.nodes.length
  refine ⟨h.allocate_fresh fn,Heap.allocate_preserves (h.node_allocate fn) obj,?_⟩
  change ((h.allocate fn).2.allocate obj).2.node (h.nodes.length+1) = _
  have size : (h.allocate fn).2.nodes.length = h.nodes.length + 1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  rw [← size]
  exact (h.allocate fn).2.node_allocate obj

def construct (host : Host) (h : World) (arg : Option Text) :
    Option (Code × ObjectId × World) := do
  guard (functionBinding.check h)
  let (c,t) ← source host h arg
  guard (functionPrototypeBinding.check t)
  return (c,allocate t)

def Created (host : Host) (h : World) (arg : Option Text) (c : Code) (i : ObjectId) (u : World) :=
  functionBinding.Read h ∧ ∃ t, SourceOf host h arg c t ∧
    functionPrototypeBinding.Read t ∧ Allocated t i u

theorem created (ok : construct host h arg = some (c,i,u)) : Created host h arg c i u := by
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,t⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,base,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded found),_,sourced made,
    RegExpMatch.Lookup.read (GeneratorMeta.guarded base),allocated _⟩

theorem origin (ok : Created permit h arg c i u) :
    ∃ t s, Objects.DynamicFunction.Prepared evaluate convert h (arguments arg)
      (.ok s,t) ∧ permitted s ∧ Compiled s c := by
  obtain ⟨t,⟨s,prep,allowed,read⟩,_,_⟩ := ok.2
  exact ⟨t,s,prep,permit_iff.mp allowed,read⟩

end JsProof.Test262.StringReplaceConstruct
