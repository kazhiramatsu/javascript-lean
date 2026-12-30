import Test262RegExpCursorStoreCall

/-! A call inside an assertion observes length on the returned object.
When the result is assigned, require its allocation provenance before
observing the array brand, length and first element. -/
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
open RegExpArrayResult (Classified)

structure ArrayProbe where
  subject : Text
  isArray : Bool
  count : Nat
  first : Text
  deriving Lean.ToExpr

def answer (p : Header) (x : ArrayProbe) (j : ObjectId) : List Lookup :=
  let saved := binding p.names.answer (.object j)
  RegExpItems.brandPath ++
    [saved,saved,⟨j,Assign.lengthKey,number x.count⟩,saved,⟨j,key "0",.primitive (.text x.first)⟩]

def store (p : Header) (f : Frame) (x : ArrayProbe) (h : World) : Option World := do
  let (j,u) ← invoke p f x.subject h
  let t ← place u p.names.answer (.object j)
  let _ ← t.node j
  if x.isArray && resolve t (answer p x j) then some t else none

def Stored (p : Header) (f : Frame) (x : ArrayProbe) (h t : World) :=
  ∃ j u, Invoked p f x.subject h j u ∧ Placed u p.names.answer (.object j) t ∧
    Classified 1 j t ∧ x.isArray = true ∧ Resolved t (answer p x j)

theorem stored (ok : store p f x h = some t) : Stored p f x h t := by
  obtain ⟨⟨j,u⟩,run,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨z,write,tail⟩ := Assign.bind_some_iff.mp next
  obtain ⟨_,live,done⟩ := Assign.bind_some_iff.mp tail
  split at done
  next yes =>
    cases done
    obtain ⟨brand,seen⟩ := Bool.and_eq_true_iff.mp yes
    have evidence := invoked run
    exact ⟨j,u,evidence,placed write,RegExpSymbolCall.stillArray evidence.2.2.2.2 live,
      brand,resolved seen⟩
  next => cases done

inductive Line where
  | assign (v : Operand)
  | cursor (v : Operand)
  | flag (value : Bool)
  | descriptor (x : Probe)
  | inline (s : Text) (count : Nat)
  | saved (x : ArrayProbe)
  deriving Lean.ToExpr

def step (p : Header) (f : Frame) (h : World) : Line → Option World
  | .assign v => write p f v h
  | .cursor v => if resolve h (cursor p f v) then some h else none
  | .flag b => if (binding p.flag (flagValue b)).check h then some h else none
  | .descriptor x => inspect p f x h
  | .inline s count => do
    let (j,t) ← invoke p f s h
    if read t j Assign.lengthKey (.number (.ofNat count)) then some t else none
  | .saved x => store p f x h

inductive Step (p : Header) (f : Frame) (h : World) : Line → World → Prop where
  | assign : Written p f v h t → Step p f h (.assign v) t
  | cursor : Resolved h (cursor p f v) → Step p f h (.cursor v) h
  | flag : (binding p.flag (flagValue b)).Read h → Step p f h (.flag b) h
  | descriptor : Inspected p f x h t → Step p f h (.descriptor x) t
  | inline : Invoked p f s h j t → Saw t j Assign.lengthKey (.number (.ofNat n)) →
      Step p f h (.inline s n) t
  | saved : Stored p f x h t → Step p f h (.saved x) t

theorem stepped (ok : step p f h x = some t) : Step p f h x t := by
  cases x with
  | assign => exact .assign (written ok)
  | cursor =>
    rw [step] at ok
    split at ok
    next yes => cases ok;exact .cursor (resolved yes)
    next => cases ok
  | flag =>
    rw [step] at ok
    split at ok
    next yes => cases ok;exact .flag (Lookup.read yes)
    next => cases ok
  | descriptor => exact .descriptor (inspected ok)
  | inline s n =>
    obtain ⟨⟨j,u⟩,call,tail⟩ := Assign.bind_some_iff.mp ok
    change (if read u j Assign.lengthKey (.number (.ofNat n)) then some u else none) = some t at tail
    split at tail
    next yes => cases tail;exact .inline (invoked call) (saw yes)
    next => cases tail
  | saved => exact .saved (stored ok)

end JsProof.Test262.RegExpCursorStore
