import Test262StringReplaceConstructCreate
import Test262StringAtPrimitive

/-! Project the globals and callable nodes touched by the two Programs.
In each realm install the relevant String intrinsic alone. Each ordinary
function allocation includes a fresh prototype with a constructor link.
Function names and source spelling are observed only via toString. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

def method : Segment → String
  | .slice => "slice"
  | .substring => "substring"

def intrinsic := StringReplaceConstruct.initial.nodes.length
def spanId := intrinsic+1
def fn := spanId+1
def valueFn := fn+2
def selfFn := valueFn+2

def initial (m : Segment) : World :=
  let h := StringReplaceConstruct.initial
  let f := (h.node functionPrototype).getD {}
  let s := (h.node 13).getD {}
  let t := h.setNode functionPrototype (f.put Conversion.toStringKey (link intrinsic))
  let u := t.setNode 13 (s.put (key (method m)) (link spanId))
  {u with nodes := u.nodes ++ [proto functionPrototype,proto functionPrototype]}

def node (i : ObjectId) := proto functionPrototype [GeneratorMeta.link (i+1) true]

def allocate (h : World) : World :=
  let i := h.nodes.length
  ((h.allocate (node i)).2.allocate (StringReplacePlain.parent i)).2

def Fresh (h : World) (i : ObjectId) (u : World) :=
  h.node i = none ∧ u.node i = some (node i) ∧
    u.node (i+1) = some (StringReplacePlain.parent i)

theorem fresh (h : World) : Fresh h h.nodes.length (allocate h) := by
  let i := h.nodes.length
  refine ⟨h.allocate_fresh (node i),Heap.allocate_preserves (h.node_allocate (node i)) _,?_⟩
  have size : (h.allocate (node i)).2.nodes.length = h.nodes.length+1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  change ((h.allocate (node i)).2.allocate (StringReplacePlain.parent i)).2.node
    (h.nodes.length+1) = some (StringReplacePlain.parent i)
  rw [← size]
  exact (h.allocate (node i)).2.node_allocate _

def put (h : World) (i : ObjectId) (k : Key) (v : ObjectId) : World :=
  h.setNode i (((h.node i).getD {}).put k (.fresh (.object v)))

def Written (h : World) (i : ObjectId) (k : Key) (v : ObjectId) :=
  Objects.Set getter h i k (.object v) (.object i) 3 (.normal true,put h i k v)

def declared (m : Segment) := allocate (initial m)
def valued (m : Segment) := put (allocate (declared m)) fn Conversion.valueOfKey valueFn

def installed : Segment → World
  | .substring => valued .substring
  | .slice => put (allocate (valued .slice)) fn Conversion.toStringKey selfFn

end JsProof.Test262.StringFunctionSpan
