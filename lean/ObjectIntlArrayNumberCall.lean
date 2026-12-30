import ObjectIntlArrayNumberSettings
import ObjectInvoke
import ObjectArrayLocale
import ObjectArrayJoinDense

/-!
A primitive lookup boxes +0 and obtains Number.prototype.toLocaleString. The method still receives the original primitive and both arguments. Quantify over every representable host answer to this exact immutable request. Nothing fixes an ICU string or a separator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ArrayNumber
open Values (Text)
open Options (field)
abbrev Store := Heap Unit
def key := field "toLocaleString"
def proto := ({prototype:=some 0}:Object).put key (.data (.object 2) true false true)
def dense := ArrayJoin.Dense.array id [n]
def initial : Store := ⟨[{},proto,{},options,dense],()⟩
def boxed (h : Store) := (h.allocate {prototype:=some 1}).2
def text (reply : Text) : Value := .primitive (.text reply)

structure Frame (h : Store) : Prop where
  root : h.node 0 = some {}
  prototype : h.node 1 = some proto
  method : h.node 2 = some {}
  bag : h.node 3 = some options
  receiver : h.node 4 = some dense

theorem start : Frame initial := ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {h : Store} {reply : Text}

theorem Frame.next (f : Frame h) : Frame (boxed h) :=
  ⟨Heap.allocate_preserves f.root _,Heap.allocate_preserves f.prototype _,
    Heap.allocate_preserves f.method _,Heap.allocate_preserves f.bag _,Heap.allocate_preserves f.receiver _⟩

def method (reply : Text) : Invocation.Operations Unit where
  realm := ⟨0,fun _ => some 1,fun s _ _ => s⟩
  get h i k v := Objects.get (fun _ _ _ u => (.typeError,u)) h i k v 2
  callable _ i := decide (i=2)
  call h j self params := do
    guard (j=2 ∧ self=n ∧ params=args)
    return (.normal (text reply),h)

def Formatted (h : Store) (reply : Text) :=
  Invocation.Invoked (method reply) h n key args (.normal (text reply),boxed h) ∧
  Reads (boxed h) ∧ Frame (boxed h)

theorem formatted (frame : Frame h) (reply : Text) : Formatted h reply := by
  refine ⟨.method (t:=boxed h) (fn:=.object 2) (.property (i:=h.nodes.length) rfl ?_)
    (.called rfl ?_),optionOrder frame.next.root frame.next.bag,frame.next⟩
  · exact Objects.get_iff.mp ⟨some ⟨1,.data (.object 2) true false true⟩,
      .parent (o:={prototype:=some 1}) (Heap.node_allocate _ _) rfl rfl
        (.own frame.next.prototype (Object.own_put _ _ _)),.data⟩
  · dsimp only [method]
    rw [guard,ite_eq_left (show 2=2 ∧ n=n ∧ args=args from ⟨rfl,rfl,rfl⟩)]
    rfl

def steps (base : ArraySearch.Ops Unit) (reply : Text) : TypedArrays.Locale.Ops Unit where
  base := base
  invoke h x params := Invocation.invoke (method reply) h x key params
  text h x := do
    let .primitive (.text s) := x | none
    return (.normal s,h)

theorem single (frame : Frame h) (base : ArraySearch.Ops Unit) (reply : Text) :
    ArrayJoin.element ((steps base reply).adapt args) h n = some (.normal reply,boxed h) := by
  change Outcome.after (Invocation.invoke (method reply) h n key args)
    (fun x t => (steps base reply).text t x) = _
  rw [Invocation.invoke_iff.mpr (formatted frame reply).1]
  rfl

def ordinary (reply : Text) := steps (ArrayJoin.Dense.base dense 4) reply

theorem measured (h : Store) (reply : Text) :
    ArrayJoin.measure ((ordinary reply).adapt args) h 4 = some (.normal 1,h) := by
  have got : (ordinary reply).base.get h 4 Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat 1))),h) := rfl
  rw [ArrayJoin.length_read (ops:=(ordinary reply).adapt args) got]
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (.ofNat 1))),h) = _
  rw [ArraySearch.length_nat (by decide)]

theorem array (frame : Frame h) (sep : Text) (fits : Text.Representable reply) :
    ArrayLocale.Ran (ordinary reply) h (.object 4) sep args (.normal reply,boxed h) 1 := by
  have picks : ArrayJoin.Picks ((ordinary reply).adapt args) 4 h 0 [reply] (boxed h) :=
    .more (t:=h) (u:=boxed h)
      (ArrayJoin.Dense.indexed id (xs:=[n]) (i:=0) (x:=n) (show 1 ≤ Arrays.maxLength by decide) rfl 4 h)
      (single frame _ reply) .done
  exact ArrayLocale.from_pieces (sep:=sep) (measured h reply) picks fits.2

theorem relation (sep : Text) (fits : Text.Representable reply) :
    Arrays.literal none [some n] = initial.node 4 ∧
    ArrayLocale.Ran (ordinary reply) initial (.object 4) sep args (.normal reply,boxed initial) 1 ∧
    Formatted initial reply ∧ Formatted (boxed initial) reply :=
  ⟨rfl,array start sep fits,formatted start reply,formatted start.next reply⟩

end JsProof.Objects.Intl.ArrayNumber
