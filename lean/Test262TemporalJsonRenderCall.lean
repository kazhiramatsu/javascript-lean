import Test262TemporalJsonRenderSyntax

/-!
Require the internal slot at the receiver and read the method from
its prototype. A toJSON call accepts any argument list without an
operation on its elements. Default toString is restricted to zero
arguments here. Both leave the heap unchanged.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (lengthKey)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {m : Method}
  {i a : ObjectId} {x : Row} {xs : List Row} {p : Program}

structure Live (r : Realm) (m : Method) (f : Family) (w : World S) : Prop where
  first : TemporalBuiltin.ValueSlot w.heap r.root f.name r.ctor
  proto : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype f)
  method : TemporalBuiltin.ValueSlot w.heap (r.prototype f) m.name r.fn
  constructorFn : r.calls r.ctor = true
  callable : r.calls r.fn = true

theorem Live.keep (live : Live r m f w) (h : w.extendsHeap t) : Live r m f t :=
  ⟨TemporalBrand.keeps h live.first,TemporalBrand.keeps h live.proto,
    TemporalBrand.keeps h live.method,live.constructorFn,live.callable⟩

namespace Example
open TemporalInvalid.Example (box realm)
def world (m : Method) (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{}, {},TemporalBuiltin.Example.owner 4,box m.name 5,{},box "constructor" 7,{}],()⟩,
    fun _ => none,0⟩

theorem live (m : Method) (f : Family) : Live realm m f (world m f) :=
  ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,Object.own_put _ _ _⟩,rfl,rfl⟩
end Example

structure Stored (r : Realm) (f : Family) (w : World S) (x : Row) (i : ObjectId) : Prop where
  content : ∃ v, Good f x v ∧ w.internal i = some v
  node : w.heap.node i = some {prototype := some (r.prototype f)}

theorem Stored.keep (item : Stored r f w x i) (h : w.extendsHeap t) :
    Stored r f t x i := by
  obtain ⟨v,g,slot⟩ := item.content
  obtain ⟨node,same⟩ := h.2 _ _ item.node
  exact ⟨⟨v,g,same.trans slot⟩,node⟩

structure Constructed (r : Realm) (f : Family) (w : World S) (x : Row)
    (i : ObjectId) (t : World S) : Prop where
  path : ∀ strict, TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor f.name)
  created : ∃ v, Good f x v ∧ w.create r.prototype v = some (i,t) ∧ w.Created r.prototype v i t

theorem construct (live : Live r m f w) (ok : Row.check f x = true) :
    ∃ i t, Constructed r f w x i t ∧ Stored r f t x i ∧ w.extendsHeap t := by
  obtain ⟨v,g⟩ := checked ok
  obtain ⟨i,t,made,h⟩ := World.created w r.prototype g.arguments.2.2.2
  refine ⟨i,t,⟨fun strict => TemporalBuiltin.resolved strict (.ctor live.first),v,g,made,h⟩,
    ⟨⟨v,g,h.2.2.2.1⟩,?_⟩,h.2.2.2.2.2.2⟩
  rw [← g.family]
  exact h.2.2.1

def supported (m : Method) (args : List V) := m = .json ∨ args = []

def invoke (m : Method) (f : Family) (w : World S) (id : ObjectId) (args : List V) :=
  enter w.slots (.require f) (.object id) args w.heap fun i xs heap =>
    if m = .json ∨ xs.isEmpty = true then
      match w.internal i with
      | some v => (Render.encode .auto v).map fun s => (.normal (text s),heap)
      | none => none
    else none

structure Printed (r : Realm) (m : Method) (f : Family) (w : World S) (x : Row) (i : ObjectId) : Prop where
  item : Stored r f w x i
  read : ∀ call, Get call w.heap i (key m.name) (.object i) 2 (.normal (.object r.fn),w.heap)
  callable : r.calls r.fn = true
  output : ∀ args, supported m args → invoke m f w i args = some (.normal (text x.expected),w.heap)

theorem print_row (live : Live r m f w) (item : Stored r f w x i) : Printed r m f w x i := by
  obtain ⟨v,g,slot⟩ := item.content
  obtain ⟨o,proto,own⟩ := live.method
  have ready : Ready r w f i := ⟨v,slot,g.family,g.arguments.2.2.2,item.node⟩
  refine ⟨item,fun _ => ⟨_,Search.parent item.node rfl rfl (.own proto own),Objects.Read.data⟩,
    live.callable,?_⟩
  intro args ok
  have allow : m = .json ∨ args.isEmpty = true := by
    rcases ok with j|rfl
    · exact .inl j
    · exact .inr rfl
  rw [invoke,accepted ready.branded]
  rw [ite_eq_left allow,slot]
  dsimp only
  rw [g.output.ascii]
  rfl

end JsProof.Test262.TemporalJsonRender
