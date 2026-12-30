import Test262RegExpSymbolCallRealm

/-! Observe the two own function properties and obtain an actual
fresh descriptor object for the symbol slot on RegExp.prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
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

structure Header where
  kind : RegExpProtocol.Kind
  names : Names
  title : Text
  length : Nat
  configurable : Bool
  enumerable : Bool
  writable : Bool
  deriving Lean.ToExpr

def present (k : RegExpProtocol.Kind) (h : World) : Bool :=
  match h.node prototype with
  | some o => decide (o.own k.key = some (link k.index))
  | none => false

theorem returned (ok : present k h = true) :
    ∃ j t, getOwnDescriptor h prototype 0 k.key = some (.normal (.object j),t) ∧
      Fresh h t 0 j (link k.index) := by
  unfold present at ok
  split at ok
  next o found => exact IntrinsicOwn.returned found (of_decide_eq_true ok) _
  next => cases ok

def metadataCheck (x : Header) (h : World) :=
  let k := x.kind
  ((resolve h (methodPath k) && read h k.index (key "name") (.text x.title)) &&
    read h k.index Assign.lengthKey (.number (.ofNat x.length))) &&
      (resolve h (descriptorPath k) && present k h)

structure ObservedMetadata (x : Header) (h : World) : Prop where
  symbol : Resolved h (methodPath x.kind)
  title : Saw h x.kind.index (key "name") (.text x.title)
  size : Saw h x.kind.index Assign.lengthKey (.number (.ofNat x.length))
  request : Resolved h (descriptorPath x.kind)

def inspect (x : Header) (j : ObjectId) (h : World) :=
  ((binding x.names.desc (.object j)).check h &&
    read h j (key "configurable") (.flag x.configurable)) &&
    (read h j (key "enumerable") (.flag x.enumerable) && read h j (key "writable") (.flag x.writable))

structure Inspected (x : Header) (j : ObjectId) (h : World) : Prop where
  variableRead : (binding x.names.desc (.object j)).Read h
  configurable : Saw h j (key "configurable") (.flag x.configurable)
  enumerable : Saw h j (key "enumerable") (.flag x.enumerable)
  writable : Saw h j (key "writable") (.flag x.writable)

def prepare (x : Header) : Option World := do
  let h ← declare x.names
  if metadataCheck x h then
    let (.normal (.object j),t) ← getOwnDescriptor h prototype 0 x.kind.key | none
    let u ← place t x.names.desc (.object j)
    if inspect x j u then some u else none
  else none

def Prepared (x : Header) (u : World) :=
  Installed x.kind initial ∧ ∃ h j t, Declared x.names h ∧ ObservedMetadata x h ∧
    getOwnDescriptor h prototype 0 x.kind.key = some (.normal (.object j),t) ∧
    Fresh h t 0 j (link x.kind.index) ∧ Placed t x.names.desc (.object j) u ∧ Inspected x j u

theorem prepared (ok : prepare x = some u) : Prepared x u := by
  obtain ⟨h,decl,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next valid =>
    obtain ⟨props,path⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨first,size⟩ := Bool.and_eq_true_iff.mp props
    obtain ⟨found,title⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨request,presence⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨j,t,call,fresh⟩ := returned presence
    rw [call] at rest
    change (do
      let finalHeap ← place t x.names.desc (.object j)
      if inspect x j finalHeap then some finalHeap else none) = some u at rest
    obtain ⟨v,write,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next checked =>
      cases done
      obtain ⟨first,others⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨instanceRead,config⟩ := Bool.and_eq_true_iff.mp first
      obtain ⟨enumerable,writable⟩ := Bool.and_eq_true_iff.mp others
      exact ⟨installed _,h,j,t,declared decl,⟨resolved found,saw title,saw size,resolved request⟩,
        call,fresh,placed write,⟨Lookup.read instanceRead,saw config,saw enumerable,saw writable⟩⟩
    next => cases done
  next => cases rest

end JsProof.Test262.RegExpSymbolCall
