import Test262RegExpSplitInheritedFrame

/-! Perform both calls on the same identity with untouched original
slots. The two calls may use independently chosen subjects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitInherited
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpModifier (createRx Entered entered Decoded)
open RegExpItems (objId)
open RegExpGroupView (checkArray ComparedTo compared)
open TopLevel (Env)
open RegExpLexicalMatch (Local localValue local_iff Initialized stored)
open StringMatchIterator (ctor builtinExec)

def context (p : Program) (x : Frame) (first : Bool) (lit : Literal) : Context :=
  ⟨x.rx,p.pattern,x.scope,first,lit⟩

def row (p : Program) (x : Frame) (h : World) (first : Bool) (r : Call) :
    Option (Frame × World) := do
  let lit ← RegExpModifier.compile (input p.pattern first)
  let .object i ← localValue x.env p.name | none
  if i = x.rx ∧ resolve h (Kind.split.path x.rx) = true then
    let (j,t) ← invoke (context p x first lit) h r.subject
    let f ← update x.env p.result (.object j) first
    let .object k ← localValue f p.result | none
    if k = j then return ({x with env := f},← checkArray t k r.expected) else none
  else none

structure Row (p : Program) (x : Frame) (h : World) (first : Bool) (r : Call)
    (y : Frame) (u : World) : Prop where
  keep : y.rx = x.rx ∧ y.scope = x.scope
  readRx : ∀ strict, Local strict x.env p.name (.object x.rx)
  callee : Resolved h (Kind.split.path x.rx)
  result : ∃ lit j t, Decoded (input p.pattern first) lit ∧
    Invocation (context p x first lit) h r.subject j t ∧
    Updated x.env p.result (.object j) first y.env ∧
    (∀ strict, Local strict y.env p.result (.object j)) ∧
    ComparedTo t j r.expected u

theorem finished (ok : row p x h first r = some (y,u)) : Row p x h first r y u := by
  unfold row at ok
  obtain ⟨lit,compiled,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,bound,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  rename_i i
  split at ok
  case isFalse => cases ok
  rename_i yes
  obtain ⟨same,ready⟩ := yes
  subst i
  obtain ⟨⟨j,t⟩,call,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,saved,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,seen,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  rename_i k
  split at ok
  next hit =>
    subst k
    obtain ⟨w,compare,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨⟨rfl,rfl⟩,fun _ => local_iff.mp bound,resolved ready,
      lit,j,t,RegExpModifier.decoded compiled,invoked call,updated saved,
      fun _ => local_iff.mp seen,compared compare⟩
  next => cases ok

def phase (p : Program) : Option (Frame × World) := do
  let (x,h) ← beginCase p
  row p x h true p.before

def finish (p : Program) (a : Frame × World) : Option (Frame × World) := do
  let t ← reset a.2
  row p a.1 t false p.after

def check (p : Program) := ((phase p).bind (finish p)).isSome

def Verified (p : Program) :=
  ∃ x h y t v z w, Began p x h ∧ Row p x h true p.before y t ∧ Reset t v ∧
    Row p y v false p.after z w ∧ z.rx = x.rx ∧ z.scope = x.scope

theorem linked (first : phase p = some a) (second : (finish p a).isSome = true) :
    Verified p := by
  obtain ⟨y,t⟩ := a
  obtain ⟨⟨x,h⟩,start,ran⟩ := Assign.bind_some_iff.mp first
  cases done : finish p (y,t) with
  | none => rw [done] at second; cases second
  | some result =>
    obtain ⟨z,w⟩ := result
    obtain ⟨v,switch,run⟩ := Assign.bind_some_iff.mp done
    have one := finished ran
    have two := finished run
    exact ⟨x,h,y,t,v,z,w,began start,one,changed switch,two,two.keep.1.trans one.keep.1,
      two.keep.2.trans one.keep.2⟩

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : phase p with
  | none => rw [hit] at ok;cases ok
  | some pair => rw [hit] at ok;exact linked hit ok

/- A checkpoint never proposes the inherited property changes.
Only newly allocated nodes and the lexical environment are proposed.
The kernel compares the full post-state before replaying the reset. -/
structure Ticket where
  frame : Frame
  appended : List Objects.Object
  deriving Lean.ToExpr

def Ticket.snapshot (a : Ticket) : Frame × World :=
  (a.frame,{moved with nodes := moved.nodes ++ a.appended})

def ticket (p : Program) : Option Ticket := do
  let (x,h) ← phase p
  return ⟨x,h.nodes.drop moved.nodes.length⟩

theorem resumed {t : Ticket} (first : phase p = some t.snapshot)
    (second : (finish p t.snapshot).isSome = true) : check p = true := by
  rw [check,first]
  exact second

end JsProof.Test262.RegExpSplitInherited
