import Test262RegExpMatchEventsArrays

/-! The lastIndex getter reads from the elision-preserving cursor
array. The setter consults the other array with the same live index. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open RegExpSearchTrace (array Built built)
open RegExpCartesian (loadText loaded)

def prepare (p : Header) (x : Data) (h : World) : Option (Site × World) := do
  let t ← reset p x h
  let (table,u) := t.allocate RegExpExecFallback.empty
  let (bases,b) ← fill p table 0 u x.results
  let c ← place b p.names.results (.object table)
  let d ← array c p.names.cursors x.cursors
  let e ← array d p.names.expected x.expected
  let subject ← loadText e p.names.subject
  return (⟨receiverId,subject,table,bases,c.nodes.length,d.nodes.length⟩,e)

def Prepared (p : Header) (x : Data) (h : World) (s : Site) (v : World) :=
  ∃ t b c d left right, Reset p x h t ∧
    Filled p t.nodes.length 0 (t.allocate RegExpExecFallback.empty).2 x.results s.bases b ∧
    Placed b p.names.results (.object t.nodes.length) c ∧
    Built c p.names.cursors x.cursors left d ∧ Built d p.names.expected x.expected right v ∧
    (binding p.names.subject (text s.subject)).Read v ∧
    s = ⟨receiverId,s.subject,t.nodes.length,s.bases,c.nodes.length,d.nodes.length⟩

theorem prepared (ok : prepare p x h = some (s,v)) : Prepared p x h s v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  obtain ⟨_,k,l⟩ := Assign.bind_some_iff.mp j
  obtain ⟨_,m,n⟩ := Assign.bind_some_iff.mp l
  cases n
  obtain ⟨_,left⟩ := built g
  obtain ⟨_,right⟩ := built k
  exact ⟨_,_,_,_,_,_,reset_ok a,filled c,placed e,left,right,loaded m,rfl⟩

end JsProof.Test262.RegExpMatchEvents
