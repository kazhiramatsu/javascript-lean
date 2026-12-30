import Test262RegExpSplitCollect
import Test262RegExpFlagSwap

/-! Both global variables are present before evaluating either
initializer. The property descriptor's concise method has its own
fresh function identity, separate from the separator literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitIsRegExp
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
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpFlagSwap (descriptor hooks)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpTextSeparator (initial)
open RegExpReplaceCompile (fnObject)

structure Program where
  flag : String
  receiver : String
  source : Source
  start : Bool
  write : Bool
  subject : Text
  expected : Bool
  deriving Lean.ToExpr

def bit (b : Bool) := Objects.Value.primitive (.flag b)

def path (p : Program) (i : ObjectId) :=
  RegExpSplitRealm.definers ++ RegExpBirth.lookup p.receiver i :: Kind.matches.name

def install (p : Program) (h : World) (i : ObjectId) : Option (ObjectId × World) := do
  if resolve h (path p i) then
    let (d,f,t) := descriptor h
    let (.normal (.object j),v) ← Objects.Properties.defineProperty .object (hooks f) t 3
      (.object i) matchKey (.object d) | none
    if j = i then return (f,v) else none
  else none

def Installed (p : Program) (h : World) (i f : ObjectId) (v : World) :=
  Resolved h (path p i) ∧ ∃ d t, descriptor h = (d,f,t) ∧ h.node d = none ∧
    (h.allocate (proto 0)).2.node f = none ∧
    Objects.Properties.defineProperty .object (hooks f) t 3 (.object i) matchKey (.object d)
      = some (.normal (.object i),v)

theorem installed (ok : install p h i = some (f,v)) : Installed p h i f v := by
  unfold install at ok
  split at ok
  next bindings =>
    obtain ⟨_,define,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next j w =>
      split at ok
      next yes =>
        cases ok
        subst j
        exact ⟨resolved bindings,_,_,rfl,h.allocate_fresh (proto 0),
          (h.allocate (proto 0)).2.allocate_fresh fnObject,define⟩
      next => cases ok
    next => cases ok
  next => cases ok

structure Site where
  program : Program
  literal : Literal
  id : ObjectId
  scope : StringFlags.Scope
  getterId : ObjectId

def setup (p : Program) : Option (Site × World) := do
  let a ← GlobalVar.introduce globalId initial (key p.flag)
  let b ← GlobalVar.introduce globalId a (key p.receiver)
  let c ← place b p.flag (bit p.start)
  let (lit,i,r) ← make p.source c
  let h ← place r.heap p.receiver (.object i)
  let (f,t) ← install p h i
  return (⟨p,lit,i,r.scope,f⟩,t)

def Prepared (p : Program) (x : Site) (t : World) :=
  x.program = p ∧ ∃ a b c r h, (∀ strict, GlobalVar.Introduced globalId strict
      initial (key p.flag) a ∧ GlobalVar.Introduced globalId strict a (key p.receiver) b) ∧
    Placed b p.flag (bit p.start) c ∧ Created p.source c x.literal x.id r ∧
    x.scope = r.scope ∧ Placed r.heap p.receiver (.object x.id) h ∧
    Installed p h x.id x.getterId t

theorem prepared (ok : setup p = some (x,t)) : Prepared p x t := by
  unfold setup at ok
  obtain ⟨a,first,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,second,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨c,init,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨lit,i,r⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,set,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,v⟩,put,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨rfl,a,b,c,r,h,fun mode => ⟨GlobalVar.introduced first mode,
    GlobalVar.introduced second mode⟩,placed init,created made,rfl,placed set,installed put⟩

end JsProof.Test262.RegExpSplitIsRegExp
