import Test262RegExpCursorStoreEnvironment

/-! A lastIndex write has no numeric conversion. The descriptor
probe materializes a fresh record, stores it and reads its four fields
in source order, preserving an object-valued data property by identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpCursorStore
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open IntrinsicOwn (getOwnDescriptor Fresh)
open RegExpSymbolCall (initial binding)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpSyntax (Literal)

inductive Operand where
  | box
  | number (x : Values.Number)
  deriving Lean.ToExpr

def Operand.value (f : Frame) : Operand → Objects.Value
  | .box => .object f.receiver
  | .number x => .primitive (.number x)

def Operand.path (p : Header) (f : Frame) : Operand → List Lookup
  | .box => [binding p.box (.object f.receiver)]
  | .number _ => []

def base (p : Header) (f : Frame) := binding p.names.rx (.object f.rx.id)
def index (f : Frame) (v : Operand) : Lookup := ⟨f.rx.id,lastKey,v.value f⟩
def cursor (p : Header) (f : Frame) (v : Operand) :=
  [base p f,index f v] ++ v.path p f

def write (p : Header) (f : Frame) (v : Operand) (h : World) : Option World :=
  if resolve h (base p f :: v.path p f) then
    RegExpMatchReject.put h f.rx.id lastKey (v.value f)
  else none

def Written (p : Header) (f : Frame) (v : Operand) (h t : World) :=
  Resolved h (base p f :: v.path p f) ∧
    Objects.Set StringScripts.getter h f.rx.id lastKey (v.value f) (.object f.rx.id) 3
      (.normal true,t)

theorem written (ok : write p f v h = some t) : Written p f v h t := by
  unfold write at ok
  split at ok
  next yes => exact ⟨resolved yes,RegExpMatchReject.written ok⟩
  next => cases ok

structure Probe where
  enumerable : Bool
  configurable : Bool
  value : Operand
  writable : Bool
  deriving Lean.ToExpr

def descriptorPath (p : Header) (f : Frame) : List Lookup :=
  [⟨globalId,key "Object",.object objId⟩,
    ⟨objId,key "getOwnPropertyDescriptor",.object RegExpSymbolCall.ownId⟩,base p f]

def fields (p : Header) (f : Frame) (x : Probe) (j : ObjectId) : List Lookup :=
  let desc := binding p.names.desc (.object j)
  [desc,⟨j,key "enumerable",flagValue x.enumerable⟩,
   desc,⟨j,key "configurable",flagValue x.configurable⟩,
   desc,⟨j,key "value",x.value.value f⟩] ++ x.value.path p f ++
    [desc,⟨j,key "writable",flagValue x.writable⟩]

def inspect (p : Header) (f : Frame) (x : Probe) (h : World) : Option World := do
  let o ← h.node f.rx.id
  let _ ← o.own lastKey
  if resolve h (descriptorPath p f) then
    let (.normal (.object j),u) ← getOwnDescriptor h f.rx.id 0 lastKey | none
    let t ← place u p.names.desc (.object j)
    if resolve t (fields p f x j) then some t else none
  else none

def Inspected (p : Header) (f : Frame) (x : Probe) (h t : World) :=
  ∃ o d j u, h.node f.rx.id = some o ∧ o.own lastKey = some d ∧
    Resolved h (descriptorPath p f) ∧
    getOwnDescriptor h f.rx.id 0 lastKey = some (.normal (.object j),u) ∧
    Fresh h u 0 j d ∧ j ≠ f.rx.id ∧ Placed u p.names.desc (.object j) t ∧
    Resolved t (fields p f x j)

theorem inspected (ok : inspect p f x h = some t) : Inspected p f x h t := by
  obtain ⟨o,node,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,own,tail⟩ := Assign.bind_some_iff.mp next
  split at tail
  next hit =>
    obtain ⟨j,u,call,fresh⟩ := IntrinsicOwn.returned node own 0
    rw [call] at tail
    change (do
      let v ← place u p.names.desc (.object j)
      if resolve v (fields p f x j) then some v else none) = some t at tail
    obtain ⟨v,changed,result⟩ := Assign.bind_some_iff.mp tail
    split at result
    next yes =>
      cases result
      exact ⟨o,d,j,u,node,own,resolved hit,call,fresh,fresh.distinct node,placed changed,resolved yes⟩
    next => cases result
  next => cases tail

end JsProof.Test262.RegExpCursorStore
