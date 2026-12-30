import Test262RegExpFlagSwap
import Test262RegExpTextSeparatorOps
import ObjectRegExpSplitOrigin

/-! The limit object holds a valueOf method. Only a call on that
object without arguments may replace exec by a newly allocated
arrow and return the primitive limit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitSwap
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Receiver fnObject)
open RegExpActions (Prototype prototype prototype_read)
open RegExpExec (execKey)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)
open RegExpTextSeparator (Source initial make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpExecArguments (read saw Saw)

structure Limit where
  owner : ObjectId
  method : ObjectId
  arrow : ObjectId
  n : Nat

def literal (h : World) (n : Nat) : Limit × World :=
  let (i,u) := h.allocate (proto 0)
  let (f,v) := u.allocate fnObject
  let t := v.setNode i (RegExpLiveCursor.literal f)
  (⟨i,f,t.nodes.length + 2,n⟩,t)

def LiteralLimit (h : World) (n : Nat) (q : Limit) (t : World) :=
  ∃ u v, h.allocate (proto 0) = (q.owner,u) ∧ h.node q.owner = none ∧
    u.allocate fnObject = (q.method,v) ∧ u.node q.method = none ∧
    t = v.setNode q.owner (RegExpLiveCursor.literal q.method) ∧
    q.arrow = t.nodes.length + 2 ∧ q.n = n

theorem limit (ok : literal h n = (q,t)) : LiteralLimit h n q t := by
  unfold literal at ok
  cases ok
  exact ⟨_,_,rfl,h.allocate_fresh (proto 0),rfl,(h.allocate (proto 0)).2.allocate_fresh fnObject,
    rfl,rfl,rfl⟩

def assign (q : Limit) (h : World) : Option World := do
  let u ← prototype h
  let (f,v) := u.allocate fnObject
  if f = q.arrow then put v StringFlags.prototype execKey (.object f) else none

def Assigned (q : Limit) (h t : World) :=
  ∃ u v, Prototype h u ∧ u.allocate fnObject = (q.arrow,v) ∧ u.node q.arrow = none ∧
    Objects.Set StringScripts.getter v StringFlags.prototype execKey (.object q.arrow)
      (.object StringFlags.prototype) 3 (.normal true,t)

theorem assigned (ok : assign q h = some t) : Assigned q h t := by
  unfold assign at ok
  obtain ⟨u,recv,tail⟩ := Assign.bind_some_iff.mp ok
  dsimp only at tail
  split at tail
  next eq =>
    refine ⟨u,(u.allocate fnObject).2,prototype_read recv,?_,?_,written ?_⟩
    · exact Prod.ext eq rfl
    · rw [← eq]; exact u.allocate_fresh fnObject
    · rw [← eq]; exact tail
  next => cases tail

def call (q : Limit) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if fn = .object q.method ∧ recv = .object q.owner ∧ args = [] then
    let t ← assign q h
    return (.normal (.primitive (.number (.ofNat q.n))),t)
  else none

def conversion (q : Limit) : Conversion.Operations State :=
  ⟨StringScripts.lookup,fun _ v => decide (v = .object q.method),call q⟩

def strings (q : Limit) : Strings.Ops State :=
  {StringScripts.operations with conversion := conversion q}

def exotic (q : Limit) : Lookup := ⟨q.owner,StringScripts.primitiveKey,.undef⟩
def methodKey (q : Limit) : Lookup := ⟨q.owner,Conversion.valueOfKey,.object q.method⟩

def numeric (q : Limit) (h : World) :=
  if (exotic q).check h && (methodKey q).check h then assign q h else none

structure Converted (q : Limit) (h t : World) : Prop where
  lookup : (exotic q).Read h ∧ (methodKey q).Read h
  changed : Assigned q h t
  cast : Strings.Coerced (strings q) h (.object q.owner) .number
    (strings q).codec.asNumber (.normal (.ofNat q.n),t)

theorem converted (ok : numeric q h = some t) : Converted q h t := by
  unfold numeric at ok
  split at ok
  next paths =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp paths
    have sym := Lookup.read a
    have fn := Lookup.read b
    have ran : call q h (.object q.method) (.object q.owner) [] =
        some (.normal (.primitive (.number (.ofNat q.n))),t) := by
      rw [call,ite_eq_left ⟨rfl,rfl,rfl⟩,ok]; rfl
    have primitive : Conversion.Ordinary (conversion q) h q.owner .number
        (.normal (.primitive (.number (.ofNat q.n))),t) :=
      .immediate (.called (out := (.normal (.primitive (.number (.ofNat q.n))),t))
        (v := .object q.method) (t := h) (get_iff.mp fn) (decide_eq_true rfl) ran)
    have value : Conversion.Exotic.FromObject (conversion q)
        (strings q).toPrimitive h q.owner (some .number)
        (.normal (.primitive (.number (.ofNat q.n))),t) :=
      .fallback (get_iff.mp sym) rfl primitive
    exact ⟨⟨sym,fn⟩,assigned ok,.value value rfl⟩
  next => cases ok

end JsProof.Test262.RegExpSplitSwap
