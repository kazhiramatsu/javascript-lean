import ObjectIntlGetter

/-!
ECMA-262 ordinary object operations in the projected realm of a throwing
options getter. Identities 1/2 denote the harness error constructor and
its prototype. Identities 3/4 denote the local constructor and its
prototype. 5/6 are the active service and its prototype. Other realm
properties are omitted only when they are not read on this path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
def Getter.errorCtor (x : Getter) : ObjectId := if x.literal then 3 else 1
def Getter.errorProto (x : Getter) : ObjectId := if x.literal then 4 else 2

def errorParent (ctor : ObjectId) : Object :=
  {prototype:=some 0,properties:=[(field "constructor",.data (.object ctor) true false true)]}
def constructor (p : ObjectId) (w : Bool) : Object :=
  {properties:=[(field "prototype",.data (.object p) w false false)]}
def serviceProto : Object := {prototype:=some 0}
def serviceObject : Object := {prototype:=some 6}

def realm := [({} : Object),constructor 2 true,errorParent 1,constructor 4 true,errorParent 3,
  constructor 6 false,serviceProto]

variable {S : Type}

structure Frame (h : Heap S) : Prop where
  quiet : h.node 0 = some {}
  origin : h.node 5 = some (constructor 6 false)
  ctor : ∀ x : Getter, h.node x.errorCtor = some (constructor x.errorProto true)
  parent : ∀ x : Getter, h.node x.errorProto = some (errorParent x.errorCtor)

variable {h : Heap S}
theorem frame (extra : S) (ns : List Object) : Frame ⟨realm ++ ns,extra⟩ := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> intro x <;> rcases x with ⟨_,b,_⟩ <;> cases b <;> rfl

theorem Frame.alloc (f : Frame h) (o : Object) : Frame (h.allocate o).2 :=
  ⟨Heap.allocate_preserves f.quiet o,Heap.allocate_preserves f.origin o,
   fun x => Heap.allocate_preserves (f.ctor x) o,fun x => Heap.allocate_preserves (f.parent x) o⟩

namespace Getter

def methodId (h : Heap S) := h.nodes.length + 1
def getter : Object := {}
def problem (x : Getter) : Object := {prototype:=some x.errorProto}

def setup (x : Getter) (h : Heap S) := (h.allocate (x.bag 0 (methodId h))).2
def ready (x : Getter) (h : Heap S) := ((x.setup h).allocate getter).2
def entered (x : Getter) (h : Heap S) := ((x.ready h).allocate serviceObject).2
def finish (x : Getter) (h : Heap S) := ((x.entered h).allocate x.problem).2
def reason (x : Getter) (h : Heap S) := (x.entered h).nodes.length

def calls (x : Getter) (h : Heap S) : Calls S := fun id self args t =>
  if id = methodId h ∧ self = .object h.nodes.length ∧ args = [] then
    (.throwValue (.object t.nodes.length),(t.allocate x.problem).2)
  else (.typeError,t)

theorem invoke (x : Getter) (h : Heap S) :
    x.calls h (methodId h) (.object h.nodes.length) [] (x.entered h) =
      (.throwValue (.object (x.reason h)),x.finish h) := by
  rw [calls,ite_eq_left ⟨rfl,rfl,rfl⟩]
  rfl

theorem named (x : Getter) (h : Heap S) :
    (x.entered h).node h.nodes.length = some (x.bag 0 (methodId h)) :=
  Heap.allocate_preserves (Heap.allocate_preserves (Heap.node_allocate h _) _) _

theorem callable (x : Getter) (h : Heap S) :
    (x.entered h).node (methodId h) = some getter := by
  have eq : methodId h = ((x.setup h).allocate getter).1 := by
    change h.nodes.length + 1 = (h.nodes ++ [x.bag 0 (methodId h)]).length
    rw [List.length_append]; rfl
  rw [eq]
  exact Heap.allocate_preserves (Heap.node_allocate _ _) _

theorem return_frame (x : Getter) (f : Frame h) : Frame (x.finish h) :=
  (((f.alloc _).alloc _).alloc _).alloc _

theorem retained (x : Getter) {i o} (slot : h.node i = some o) :
    (x.finish h).node i = some o :=
  Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves
    (Heap.allocate_preserves slot _) _) _) _

theorem identifies (x : Getter) (f : Frame h) (call : Calls S) :
    Get call (x.finish h) (x.reason h) (field "constructor") (.object (x.reason h)) 2
      (.normal (.object x.errorCtor),x.finish h) :=
  ⟨some ⟨x.errorProto,.data (.object x.errorCtor) true false true⟩,
    .parent (Heap.node_allocate _ _) rfl rfl
      (.own ((x.return_frame f).parent x) rfl),.data⟩

theorem prototype (x : Getter) (f : Frame h) (call : Calls S) :
    Get call (x.entered h) x.errorCtor (field "prototype") (.object x.errorCtor) 1
      (.normal (.object x.errorProto),x.entered h) :=
  ⟨some ⟨x.errorCtor,.data (.object x.errorProto) true false false⟩,
    .own ((((f.alloc _).alloc _).alloc _).ctor x) rfl,.data⟩

theorem checked {x : Getter} {s} (f : Frame h)
    (reached : x.reached s (keys s) = true) :
    Raises s (x.calls h) h.nodes.length x.name (.object (x.reason h)) (x.finish h)
      (keys s) (x.entered h) :=
  Getter.raises reached (x.named h) (((f.alloc _).alloc _).alloc _).quiet (x.invoke h)

end Getter

end JsProof.Objects.Intl.Options
