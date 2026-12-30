import Test262RegExpIndexCounterStep
import Test262RegExpArrayMessage

/-! Evaluate successive assignments and exec calls against one RegExp
and the same captured counter. Actual and expected Numbers agree
exactly and any String + counter argument must execute. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpIndexCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpClosures (write localVar)
open RegExpReplaceCounter (num)
open RegExpMatchReject (put written)
open RegExpArrayMessage (Message emits Emitted emitted)
open RegExpCursor (create initial)

structure Program where
  pattern : RegExpSyntax.Literal
  name : String
  start : Nat
  steps : List Instruction
  expected : Nat
  message : Message
  deriving Lean.ToExpr

def loop (x : Context) (name : String) : List Instruction → World → Option World
  | [],h => some h
  | i :: is,h => do loop x name is (← step x name i h)

inductive Trace (x : Context) (name : String) : List Instruction → World → World → Prop
  | nil : Trace x name [] h h
  | cons : Stepped x name i h t → Trace x name is t u → Trace x name (i::is) h u

theorem traced (ok : loop x name is h = some t) : Trace x name is h t := by
  induction is generalizing h with
  | nil => cases ok; exact .nil
  | cons i is ih =>
    rw [loop] at ok
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped hit) (ih tail)

def check (p : Program) : Bool := Id.run do
  let (x,h) := create p.pattern initial
  let some t := loop x p.name p.steps (write h p.name (num p.start)) | return false
  return decide (localVar t p.name = some (num p.expected)) && emits t p.expected p.message

def Verified (p : Program) :=
  ∃ x h u t, create p.pattern initial = (x,h) ∧ initial.node x.id = none ∧
    h.node x.id = some StringFlags.literal ∧ x.code = p.pattern.code ∧
    u = write h p.name (num p.start) ∧ localVar u p.name = some (num p.start) ∧
    Trace x p.name p.steps u t ∧ localVar t p.name = some (num p.expected) ∧
    Emitted t p.expected p.message

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨fresh,node,code⟩ := RegExpCursor.allocated p.pattern initial
  unfold check at ok
  dsimp only at ok
  split at ok
  next t ran =>
    obtain ⟨matched,msg⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨_,_,_,_,rfl,fresh,node,code,rfl,RegExpClosures.read_back _ _ _,
      traced ran,of_decide_eq_true matched,emitted msg⟩
  next => cases ok

end JsProof.Test262.RegExpIndexCounter
