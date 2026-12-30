import Test262SmAsyncStringRead

/-!
The ordinary property read goes through AsyncFunction.prototype to Function.prototype. The receiver is the created closure, including the method loaded from its own object. Exact source text requires HostHasSourceTextAvailable. A host that withholds source cannot pass by an implementation-dependent display fallback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncString
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take tight capture literal stringify Definition)
open GeneratorMeta (fn hidden unpack repack)

open SmAsyncConstruct (proto parent)

abbrev display := 13

def intrinsic := fn 1 "toString" 0

def base := fn 0 "" 0 [hidden "constructor" (.object 3) true,hidden "toString" (.object display) true]

def initial : World := ((SmAsyncConstruct.initial.setNode 1 base).allocate intrinsic).2

structure Ready (h : World) : Prop where
  root : h.node 1 = some base
  asyncParent : h.node proto = some parent
  toString : h.node display = some intrinsic

theorem installed : Ready initial := ⟨rfl,rfl,rfl⟩

theorem Ready.next (ok : Ready h) (o : Object) : Ready (h.allocate o).2 :=
  ⟨Heap.allocate_preserves ok.root _,Heap.allocate_preserves ok.asyncParent _,
    Heap.allocate_preserves ok.toString _⟩

def address : AsyncSourceText.Address := ⟨.object,ascii "foo",.value⟩
def Query.definition (q : Query) : Definition :=
  match q.form with
  | .method => .method address address q.slice
  | _ => .literal q.slice

theorem Query.source (q : Query) : q.definition.source = q.slice ∧ q.definition.available = true := by
  obtain ⟨f,s,v⟩ := q
  cases f <;> exact ⟨rfl,rfl⟩

def Query.fnObject (q : Query) := fn proto q.form.title 3

def holder (id : ObjectId) : Object :=
  {prototype := some 0, properties := [(key "foo",.fresh (.object (id+1)))]}

def Query.frame (h : World) (q : Query) :=
  if q.form = .method then (h.allocate (holder h.nodes.length)).2 else h

def Query.next (h : World) (q : Query) := ((q.frame h).allocate q.fnObject).2

def Query.id (h : World) (q : Query) := (q.frame h).nodes.length

def Query.lookup (q : Query) (h t : World) :=
  q.form = .method →
  Get TryCatch.calls t h.nodes.length (key "foo") (.object h.nodes.length) 1
    (.normal (.object (q.id h)),t)

theorem Query.getMethod (q : Query) (h : World) : q.lookup h (q.next h) := by
  intro yes
  have stored := Heap.allocate_preserves (h.node_allocate (holder h.nodes.length)) q.fnObject
  have ref : q.id h = h.nodes.length + 1 := by
    simp only [id,frame,yes,↓reduceIte,Heap.allocate,List.length_append,List.length_nil,List.length_cons]
  rw [ref]
  refine ⟨_,.own (o:=holder h.nodes.length) ?_ rfl,.data⟩
  rw [next,frame,ite_eq_left yes]
  exact stored

theorem Ready.after (ok : Ready h) (q : Query) : Ready (q.next h) := by
  unfold Query.next
  apply Ready.next
  unfold Query.frame
  split
  · exact ok.next _
  · exact ok

theorem Ready.lookup (ok : Ready h) (q : Query) :
    Get TryCatch.calls (q.next h) (q.id h) (key "toString") (.object (q.id h)) 3
      (.normal (.object display),q.next h) := by
  have fresh : (q.next h).node (q.id h) = some q.fnObject := (q.frame h).node_allocate _
  have t := ok.after q
  exact ⟨_,.parent fresh rfl rfl (.parent t.asyncParent rfl rfl (.own t.root rfl)),.data⟩

def reflect (available : Bool) (q : Query) : Option Text :=
  if available then stringify q.definition else none

theorem hidden_source (q) : reflect false q = none := rfl

theorem exact_iff (q : Query) : reflect true q = some s ↔ q.slice = s := by
  change stringify q.definition = some s ↔ _
  rw [AsyncSourceText.stringify_iff,q.source.1,q.source.2]
  exact ⟨And.right,fun eq => ⟨rfl,eq⟩⟩

structure Observed (q : Query) (h : World) : Prop where
  created : (q.frame h).node (q.id h) = none
  slot : (q.next h).node (q.id h) = some q.fnObject
  holder : q.lookup h (q.next h)
  lookup : Get TryCatch.calls (q.next h) (q.id h) (key "toString") (.object (q.id h)) 3
    (.normal (.object display),q.next h)
  invocation : reflect true q = some q.expected

theorem observed_iff (ok : Ready h) :
    Observed q h ↔ q.slice = q.expected :=
  ⟨fun seen => (exact_iff q).mp seen.invocation,fun eq =>
    ⟨(q.frame h).allocate_fresh q.fnObject,(q.frame h).node_allocate q.fnObject,
      q.getMethod h,ok.lookup q,(exact_iff q).mpr eq⟩⟩

theorem Observed.units (seen : Observed q h) :
    q.slice.length = q.expected.length ∧
    ∀ i, Text.unitAt q.slice i = Text.unitAt q.expected i :=
  Text.equal_units.mp (Text.equal_iff.mpr ((exact_iff q).mp seen.invocation))

end JsProof.Test262.SmAsyncString
