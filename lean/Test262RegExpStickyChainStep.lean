import Test262RegExpStickyChainInvoke

/-! All reads, writes and replacements share a mutable lastIndex. Empty
object literals allocate on evaluation before the write. Saving a result
checks the subsequent variable reference in the updated global environment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpStickyChain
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
open RegExpLiveCursor (Placed place placed result)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpTemplate (site)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal)
open RegExpLiveCursor (Saved save saved)

inductive Cursor where
  | integer (negative : Bool) (magnitude : Nat)
  | stringValue (value : Text)
  | object
  deriving Lean.ToExpr

def Cursor.evaluate (h : World) : Cursor → Objects.Value × World
  | .integer neg n =>
    let v := Number.ofNat n
    (.primitive (.number (if neg then v.negate else v)),h)
  | .stringValue v => (text v,h)
  | .object =>
    let (i,t) := h.allocate (proto 0)
    (.object i,t)

inductive Command where
  | write (v : Cursor)
  | last (expected : Nat)
  | test (name : String) (input : Text)
  | literal (input template expected : Text)
  | assign (name resultName : String) (input template expected : Text)
  deriving Lean.ToExpr

def step (x : Context) (h : World) : Command → Option World
  | .write c =>
    if (RegExpBirth.lookup x.name x.id).check h then
      let (v,u) := Cursor.evaluate h c
      put u x.id lastKey v
    else none
  | .last k =>
    if (RegExpBirth.lookup x.name x.id).check h && read h x.id lastKey (.number (.ofNat k)) then some h
    else none
  | .test n s =>
    if (RegExpBirth.lookup x.name x.id).check h then probe x n s h else none
  | .literal s r expected => do
    let (answer,t) ← invoke x s r h
    if answer = expected then some t else none
  | .assign n m s r expected => do
    if (result n (text s)).check h then
      let (answer,u) ← invoke x s r h
      let t ← save m (text answer) u
      if answer = expected then some t else none
    else none

inductive Step (x : Context) (h : World) : Command → World → Prop where
  | write : (RegExpBirth.lookup x.name x.id).Read h → Cursor.evaluate h c = (v,u) →
      Objects.Set StringScripts.getter u x.id lastKey v (.object x.id) 3 (.normal true,t) →
      Step x h (.write c) t
  | last : (RegExpBirth.lookup x.name x.id).Read h → Saw h x.id lastKey (.number (.ofNat k)) →
      Step x h (.last k) h
  | test : (RegExpBirth.lookup x.name x.id).Read h → Probed x n s h t →
      Step x h (.test n s) t
  | literal : Called x s r h expected t → Step x h (.literal s r expected) t
  | assign : (result n (text s)).Read h → Called x s r h expected u →
      Saved m (text expected) u t → Step x h (.assign n m s r expected) t

theorem stepped {x : Context} (ok : step x h c = some t) : Step x h c t := by
  cases c <;> rw [step] at ok
  case write c =>
    split at ok
    next hit =>
      cases eval : Cursor.evaluate h c with
      | mk v u =>
        rw [eval] at ok
        exact .write (Lookup.read hit) eval (written ok)
    next => cases ok
  case last =>
    split at ok
    next hit =>
      cases ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hit
      exact .last (Lookup.read a) (saw b)
    next => cases ok
  case test =>
    split at ok
    next hit => exact .test (Lookup.read hit) (probed ok)
    next => cases ok
  case literal =>
    obtain ⟨⟨_,_⟩,sent,tail⟩ := Assign.bind_some_iff.mp ok
    dsimp only at tail
    split at tail
    next same => cases same; cases tail; exact .literal (called sent)
    next => cases tail
  case assign =>
    split at ok
    next hit =>
      obtain ⟨⟨_,_⟩,sent,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,stored,done⟩ := Assign.bind_some_iff.mp tail
      split at done
      next same => cases same; cases done; exact .assign (Lookup.read hit) (called sent) (saved stored)
      next => cases done
    next => cases ok

end JsProof.Test262.RegExpStickyChain
