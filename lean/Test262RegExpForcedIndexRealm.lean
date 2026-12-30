import Test262RegExpForcedIndexPower

/-! Keep all the property operations on the ordinary heap. The record
returned by exec is an ordinary object with an own length, a zero entry
and an index. Property names here are the source's literal keys. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForcedIndex
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text Frame library)
open Compound.Power (Engine Inputs ExactAt represents)
open RegExpClosures (localVar write)
open StringScripts (getter)
open RegExpIterator (symbolId)

def mathId := RegExpTemplate.initial.nodes.length
def powId := mathId + 1
def method := proto functionPrototype

def initial : World :=
  let h := RegExpTemplate.initial
  let g := ((h.node globalId).getD {}).put (key "Math") (BoxedBrand.link mathId)
  let symbol := ((h.node symbolId).getD {}).put (key "replace")
    (.data (.symbol Symbols.Constant.replace.id) false false false)
  let math := proto 0 [(key "pow",BoxedBrand.link powId)]
  let t := (h.setNode globalId g).setNode symbolId symbol
  {t with nodes := t.nodes ++ [math,method]}

def path : List Lookup :=
  [⟨globalId,key "Math",.object mathId⟩,⟨mathId,key "pow",.object powId⟩]

def targets (i : ObjectId) :=
  RegExpMatch.symbol "replace" Symbols.Constant.replace.id ++
    [Lookup.mk i StringFlags.replacementKey (.object StringFlags.replace)]

def latch := "execWasCalled"
def flag (b : Bool) := Objects.Value.primitive (.flag b)
def numeric (x : Nat) := Objects.Value.primitive (.number (.ofNat x))

def record (s : Text) := proto 0
  [(key "length",.data (numeric 1) true true true),
   (RegExpExec.zeroKey,.data (text s) true true true),
   (key "index",.data (numeric 0) true true true)]

structure Scene where
  rx : Frame
  converter : ObjectId
  boxId : ObjectId
  matchId : ObjectId
  execId : ObjectId

def objects (x : Frame) (s : Text) (h : World) : Scene × World :=
  let (fn,t) := (write h latch (flag false)).allocate method
  let (index,u) := t.allocate (proto 0 [(key "valueOf",.data (.object fn) true true true)])
  let (result,v) := u.allocate (record s)
  let (f,w) := v.allocate method
  (⟨x,fn,index,result,f⟩,w)

def assign (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) : Option World := do
  let (.normal true,t) ← Objects.set getter h i k v (.object i) 3 | none
  return t

theorem assigned (hit : assign h i k v = some t) :
    Objects.Set getter h i k v (.object i) 3 (.normal true,t) := by
  obtain ⟨⟨answer,u⟩,done,rest⟩ := Assign.bind_some_iff.mp hit
  cases answer with
  | normal b => cases b <;> cases rest; exact set_iff.mpr done
  | _ => cases rest

def setup (s : Text) : Option (Scene × World) := do
  let (x,h) ← RegExpTemplate.create true [46] [103] initial
  let (m,t) := objects x s h
  let u ← assign t x.id RegExpExec.execKey (.object m.execId)
  if resolve u (targets x.id) then some (m,u) else none

def Ready (s : Text) (m : Scene) (u : World) :=
  ∃ x h t, RegExpTemplate.Created true [46] [103] initial x h ∧
    objects x s h = (m,t) ∧ m.rx = x ∧
    Objects.Set getter t x.id RegExpExec.execKey (.object m.execId)
      (.object x.id) 3 (.normal true,u) ∧ Resolved u (targets x.id)

theorem ready (ok : setup s = some (m,u)) : Ready s m u := by
  unfold setup at ok
  obtain ⟨⟨x,h⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,set,done⟩ := Assign.bind_some_iff.mp rest
  change (if resolve w (targets x.id) then some ((objects x s h).1,w) else none) = _ at done
  split at done
  next yes =>
    cases done
    exact ⟨x,h,(objects x s h).2,RegExpTemplate.created created,rfl,rfl,assigned set,resolved yes⟩
  next => cases done

end JsProof.Test262.RegExpForcedIndex
