import Test262RegExpMatchInput
import Test262RegExpExecArgumentsObserve
import ObjectStringCallbackPush

/-! A private array log records actual effects of the four callbacks.
Each successful push resolves the inherited method, checks the old own
length against the cursor and updates both the index and the length. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchOrder
open Objects
open Values (Text Datum)
open StringScripts (State World proto matchKey)
open RegExpMatch (borrowedBase Lookup)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open Strings.CallbackLog (push Pushed)

structure Log where
  id : ObjectId
  method : ObjectId

def Log.lookup (l : Log) : Lookup := ⟨l.id,key "push",.object l.method⟩

def cursor (h : World) := h.extra.count "entry"

def advance (h : World) : World := {h with extra.ticks := "entry" :: h.extra.ticks}

def record (l : Log) (h : World) (x : Text) : Option World := do
  if l.lookup.check h then
    let before ← h.node l.id
    let after ← push before (cursor h) (.primitive (.text x))
    return advance (h.setNode l.id after)
  else none

structure Recorded (l : Log) (h : World) (x : Text) (t : World) : Prop where
  method : l.lookup.Read h
  write : ∃ o p, h.node l.id = some o ∧ Pushed o (cursor h) (.primitive (.text x)) p ∧
    t = advance (h.setNode l.id p)
  length : cursor t = cursor h + 1
  internal : t.extra.count "called" = h.extra.count "called"

theorem recorded (ok : record l h x = some t) : Recorded l h x t := by
  unfold record at ok
  split at ok
  next method =>
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,hit,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨l.lookup.read method,⟨o,p,node,Strings.CallbackLog.pushed hit,rfl⟩,rfl,rfl⟩
  next => cases ok

structure Actions where
  prototype : Bool
  matching : Bool
  flags : Text
  argLabel : Text
  flagsLabel : Text
  textLabel : Text
  matchLabel : Text
  deriving Lean.ToExpr

structure Context where
  scope : StringFlags.Scope
  log : Log
  receiver : ObjectId
  matching : ObjectId
  flags : ObjectId
  argument : ObjectId

def method (d : Datum) : StringScripts.Body := ⟨none,.give (.atom (.datum d))⟩

def convertObject (h : World) (d : Datum) :=
  RegExpMatch.fields h [(Conversion.toStringKey,.method (method d))]

def pair (j k : ObjectId) := proto 0
  [(matchKey,.accessor (some j) none true true),
   (Strings.Protocol.flags,.accessor (some k) none true true)]

def install (r : StringFlags.Realm) : Option (Context × World) := do
  let array ← r.heap.node 1
  let (fn,t) := r.heap.allocate (proto functionPrototype)
  let v := t.setNode 1 (array.put (key "push") (BoxedBrand.link fn))
  let (log,w) := v.allocate (Arrays.build (some 1) 0 [])
  let (i,h) := w.allocate (proto 0)
  let (m,u) := h.allocate (proto functionPrototype)
  let (f,t) := u.allocate (proto functionPrototype)
  let src := t.setNode i (pair m f)
  let (a,t) ← convertObject src .undef
  return (⟨r.scope,⟨log,fn⟩,i,m,f,a⟩,t)

def poison (b : Bool) := StringFlags.Attribute.getter (.counted (.flag b))

def setup (x : Actions) : Option (Context × World) := do
  let r ← StringFlags.define borrowedBase StringFlags.prototype matchKey (poison x.prototype)
  install r

theorem prepared (ok : setup x = some (c,h)) :
    ∃ r, StringFlags.Defined borrowedBase StringFlags.prototype matchKey (poison x.prototype) r ∧
      install r = some (c,h) := by
  change Option.bind (StringFlags.define borrowedBase StringFlags.prototype matchKey (poison x.prototype)) install = some (c,h) at ok
  obtain ⟨r,defined,start⟩ := Assign.bind_some_iff.mp ok
  exact ⟨r,StringFlags.defined defined,start⟩

end JsProof.Test262.RegExpMatchOrder
