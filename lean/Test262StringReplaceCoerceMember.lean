import Test262StringReplaceCoerceBox

/-! toString is an own data property of a new ordinary object.
Its result is another fresh object. OrdinaryToPrimitive may only
inspect its type and can never enter the returned closure. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open Objects
open Values (Number Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (numberProto objectId numbers Frame)

def functionNode (i : ObjectId) (name : String) (arity : Nat) := GeneratorMeta.fn functionPrototype name arity
  [GeneratorMeta.link (i+1) true]

def prototypeNode (i : ObjectId) := StringScripts.proto 0 [(key "constructor",BoxedBrand.link i)]

def allocate (h : World) (name : String) (arity : Nat) : ObjectId × World :=
  let i := h.nodes.length
  (i,((h.allocate (functionNode i name arity)).2.allocate (prototypeNode i)).2)

def Allocated (h : World) (name : String) (arity : Nat) (i : ObjectId) (t : World) :=
  h.node i = none ∧ t.node i = some (functionNode i name arity) ∧ t.node (i+1) = some (prototypeNode i)

theorem allocated (h : World) (s : String) (n : Nat) :
    Allocated h s n (allocate h s n).1 (allocate h s n).2 := by
  let fn := functionNode h.nodes.length s n
  let obj := prototypeNode h.nodes.length
  refine ⟨h.allocate_fresh fn,Heap.allocate_preserves (h.node_allocate fn) obj,?_⟩
  change ((h.allocate fn).2.allocate obj).2.node (h.nodes.length+1) = _
  have size : (h.allocate fn).2.nodes.length = h.nodes.length + 1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  rw [← size]
  exact (h.allocate fn).2.node_allocate obj

def ordinary (i : ObjectId) := StringScripts.proto 0
  [(Conversion.toStringKey,Descriptor.fresh (.object (i+1)))]

def issue (h : World) :=
  let i := h.nodes.length
  let t := (h.allocate (ordinary i)).2
  (i,(allocate t "toString" 0).2)

def Issued (h : World) (i : ObjectId) (u : World) :=
  h.node i = none ∧ u.node i = some (ordinary i) ∧
    Allocated (h.allocate (ordinary i)).2 "toString" 0 (i+1) u

theorem issued (h : World) : Issued h (issue h).1 (issue h).2 := by
  let i := h.nodes.length
  let t := (h.allocate (ordinary i)).2
  have size : t.nodes.length = i+1 := by
    simp only [t,i,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  have hs := allocated t "toString" 0
  have here : (allocate t "toString" 0).1 = i+1 := size
  rw [here] at hs
  exact ⟨h.allocate_fresh (ordinary i),Heap.allocate_preserves
    (Heap.allocate_preserves (h.node_allocate (ordinary i)) (functionNode t.nodes.length "toString" 0)) (prototypeNode t.nodes.length),hs⟩

inductive Return where
  | literal (pat : RegExpSyntax.Literal)
  | closure
  deriving Lean.ToExpr

def construct (body : Return) (h : World) : ObjectId × World :=
  match body with
  | .literal p =>
    let (r,t) := StringPattern.create p h
    (r.context.id,t)
  | .closure => allocate h "" 3

inductive Constructed (h : World) : Return → ObjectId → World → Prop where
  | literal {r : RegExpProtocol.Instance} :
      StringPattern.Created p h r t → Constructed h (.literal p) r.context.id t
  | closure : Allocated h "" 3 i t → Constructed h .closure i t

theorem constructed (b : Return) (h : World) :
    Constructed h b (construct b h).1 (construct b h).2 := by
  cases b with
  | literal p => exact .literal (StringPattern.created p h)
  | closure => exact .closure (allocated h "" 3)

theorem fresh {h : World} (made : Constructed h b i t) : h.node i = none := by
  cases made with
  | literal built => exact built.fresh
  | closure built => exact built.1

end JsProof.Test262.StringReplaceCoerce
