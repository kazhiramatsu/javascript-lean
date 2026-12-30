import Test262RegExpCopyCreate
import Test262RegExpStrictReset
import Test262RegExpClosureValue
import Test262RegExpExecArgumentsObserve
import Test262RegExpLiveCursorHook

/-! The immutable matrix contains literals and primitive data only.
A case starts with a copy selected through original internal slots.
A closed valueOf body can reconfigure only that copy's own data slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecMatrix
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (lockWith LockedWith lockedWith)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpClosures (localVar write read_back)
open RegExpCopy (Request Pair copied Cloned cloned)
open RegExpStrictReset (initial kind paths)
open RegExpCursor (Method)
open RegExpFlags (Flag)
open RegExpTemplate (text)

structure Signed where
  negative : Bool
  magnitude : Nat
  deriving Lean.ToExpr

def Signed.value (v : Signed) : Number :=
  let n := Number.ofNat v.magnitude
  if v.negative then n.negate else n

theorem zeros :
    (Signed.mk false 0).value = .posZero ∧ (Signed.mk true 0).value = .negZero ∧
    Number.sameValue (Signed.mk false 0).value (Signed.mk true 0).value = false :=
  ⟨rfl,rfl,rfl⟩

structure Row where
  origin : RegExpModifier.Source
  cursor : Signed
  input : Text
  result : Signed
  deriving Lean.ToExpr

def Row.request (x : Row) : Request := ⟨x.origin,none⟩

structure Body where
  start : Bool
  before : Bool
  assigned : Bool
  replacement : Signed
  expected : Signed
  after : Bool
  deriving Lean.ToExpr

def fields (n : Number) : RegExpMatch.Fields :=
  [(key "value",.datum (.number n)),(key "writable",.datum (.flag false))]

def define (h : World) (i : ObjectId) (v : Number) : Option World := do
  if resolve h paths then
    let m ← lockWith ⟨h,fun _ => none⟩ i (fields v)
    return m.heap
  else none

def Defined (h : World) (i : ObjectId) (v : Number) (t : World) :=
  Resolved h paths ∧ ∃ m, LockedWith ⟨h,fun _ => none⟩ i (fields v) m ∧ m.heap = t

theorem defined (ok : define h i v = some t) : Defined h i v t := by
  unfold define at ok
  split at ok
  next yes =>
    obtain ⟨m,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨resolved yes,m,lockedWith hit,rfl⟩
  next => cases ok

def boolean (b : Bool) := Objects.Value.primitive (.flag b)

def mark (h : World) (b : Bool) := write h "called" (boolean b)

def marked (h : World) (b : Bool) := localVar h "called" = some (boolean b)

theorem set_mark (h : World) (b : Bool) : marked (mark h b) b :=
  read_back h "called" (boolean b)

structure Hook where
  target : ObjectId
  owner : ObjectId
  fn : ObjectId
  body : Body
  answer : Number

def invoke (x : Hook) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if fn = .object x.fn ∧ recv = .object x.owner ∧ args = [] ∧
      localVar h "called" = some (boolean x.body.before) then
    let t ← define (mark h x.body.assigned) x.target x.body.replacement.value
    return (.normal (.primitive (.number x.answer)),t)
  else none

structure Invoked (x : Hook) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) (o : Outcome State Objects.Value) : Prop where
  entered : fn = .object x.fn ∧ recv = .object x.owner ∧ args = []
  observed : marked h x.body.before
  updated : marked (mark h x.body.assigned) x.body.assigned
  locked : Defined (mark h x.body.assigned) x.target x.body.replacement.value o.2
  result : o.1 = .normal (.primitive (.number x.answer))

theorem invoked (ok : invoke x h fn recv args = some out) :
    Invoked x h fn recv args out := by
  unfold invoke at ok
  split at ok
  next yes =>
    obtain ⟨f,r,l,a⟩ := yes
    obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨⟨f,r,l⟩,a,set_mark _ _,defined hit,rfl⟩
  next => cases ok

end JsProof.Test262.RegExpExecMatrix
