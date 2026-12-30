import Test262RegExpSearchTraceProxy

/-! Preserve the order of element expression evaluation and the
difference between an explicit zero and an elision. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def slots (xs : List (Option Number)) := xs.map (fun x => x.map numeric)

def array (h : World) (name : String) (xs : List (Option Number)) :
    Option World := do
  let a ← Arrays.literal (some 1) (slots xs)
  place (h.allocate a).2 name (.object h.nodes.length)

structure Built (h : World) (name : String) (xs : List (Option Number))
    (a : Objects.Object) (v : World) : Prop where
  size : Arrays.lengthOf a = some ((slots xs).length,true)
  proto : a.prototype = some 1
  own : ∀ i, i < Arrays.maxLength →
    a.own (Assign.indexKey i) = (Arrays.slot (slots xs) i).map Descriptor.fresh
  stored : Placed (h.allocate a).2 name (.object h.nodes.length) v

theorem built (ok : array h name xs = some v) : ∃ a, Built h name xs a v := by
  obtain ⟨a,b,c⟩ := Assign.bind_some_iff.mp ok
  exact ⟨a,(Arrays.literal_length b).1,(Arrays.literal_length b).2,
    Arrays.literal_slot b,placed c⟩

structure Site where
  receiver : ObjectId
  results : ObjectId
  base : Option ObjectId
  cursors : ObjectId
  expected : ObjectId
  method : ObjectId

def prepare (p : Header) (i : ObjectId) (x : Data) (h : World) : Option (Site × World) := do
  let t ← reset p h
  let (base,a) ← factory p (t.allocate RegExpExecFallback.empty).2 x.index
  let b ← Arrays.insertAtEnd a t.nodes.length 0 (result base)
  let c ← place b p.names.results (.object t.nodes.length)
  let d ← array c p.names.cursors x.cursors
  let e ← array d p.names.expected x.expected
  return (⟨i,t.nodes.length,base,c.nodes.length,d.nodes.length,e.nodes.length⟩,e)

def Prepared (p : Header) (i : ObjectId) (x : Data) (h : World) (s : Site) (v : World) :=
  ∃ t a b c d left right,
    Reset p h t ∧ Constructed p (t.allocate RegExpExecFallback.empty).2 x.index s.base a ∧
    Arrays.Inserted a t.nodes.length 0 (result s.base) b ∧
    Placed b p.names.results (.object t.nodes.length) c ∧
    Built c p.names.cursors x.cursors left d ∧ Built d p.names.expected x.expected right v ∧
    s = ⟨i,t.nodes.length,s.base,c.nodes.length,d.nodes.length,v.nodes.length⟩

theorem prepared (ok : prepare p i x h = some (s,v)) : Prepared p i x h s v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  obtain ⟨_,k,l⟩ := Assign.bind_some_iff.mp j
  obtain ⟨_,m,n⟩ := Assign.bind_some_iff.mp l
  cases n
  obtain ⟨_,left⟩ := built k
  obtain ⟨_,right⟩ := built m
  exact ⟨_,_,_,_,_,_,_,reset_ok a,constructed c,Arrays.inserted e,placed g,left,right,rfl⟩

end JsProof.Test262.RegExpSearchTrace
