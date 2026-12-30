import Test262RegExpSplitCollect
import Test262RegExpLiveCursor
import Test262RegExpTextSeparatorRead
import Test262RegExpReplaceCompileProtocol

/-! Fresh object literal and arrow function. The arrow's body is a
closed string literal with no use of its lexical this. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitBorrowed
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
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpGroupView (checkArray ComparedTo compared)
open StringMatchIterator (ctor)
open RegExpSplitRealm (initial loan)

structure Program where
  name : String
  separator : Text
  global : Bool
  subject : Text
  expected : List Values.Datum
  deriving Lean.ToExpr

def Program.source (p : Program) : Source := ⟨p.separator,p.global,false⟩

structure Site where
  p : Program
  literal : Literal
  id : ObjectId
  fn : ObjectId

def fields (p : Program) (fn : ObjectId) :=
  ((proto 0).put Strings.Protocol.flags (.fresh (text p.source.flags))).put
    Conversion.toStringKey (.fresh (.object fn))

def literal (p : Program) (lit : Literal) (h : World) : Site × World :=
  let (i,u) := h.allocate (proto 0)
  let (f,v) := u.allocate fnObject
  (⟨p,lit,i,f⟩,v.setNode i (fields p f))

def prepare (p : Program) : Option (Site × World) := do
  let h ← GlobalVar.introduce globalId initial (key p.name)
  let lit ← RegExpInvalidControl.compile p.separator
  let (x,u) := literal p lit h
  return (x,← place u p.name (.object x.id))

def Prepared (p : Program) (x : Site) (t : World) :=
  x.p = p ∧ RegExpInvalidControl.Parsed p.separator x.literal ∧ Strings.allowed p.separator = true ∧
  ∃ h u, (∀ strict, GlobalVar.Introduced globalId strict initial (key p.name) h) ∧
    literal p x.literal h = (x,u) ∧ h.node x.id = none ∧
    (h.allocate (proto 0)).2.node x.fn = none ∧
    Placed u p.name (.object x.id) t

theorem prepared (ok : prepare p = some (x,t)) : Prepared p x t := by
  unfold prepare at ok
  obtain ⟨h,decl,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨lit,compiled,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,init,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨small,parsed⟩ := RegExpInvalidControl.parsed_pattern compiled
  exact ⟨rfl,parsed,small,h,_,GlobalVar.introduced decl,rfl,h.allocate_fresh (proto 0),
    (h.allocate (proto 0)).2.allocate_fresh fnObject,placed init⟩

end JsProof.Test262.RegExpSplitBorrowed
