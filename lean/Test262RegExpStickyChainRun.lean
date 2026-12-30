import Test262RegExpStickyChainStep

/-! Sequencing retains post-call state, including a failed sticky
match resetting the cursor and a successful test advancing it. -/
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

structure Program where
  names : Bindings
  pattern : Text
  commands : List Command
  deriving Lean.ToExpr

def run (x : Context) : List Command → World → Option World
  | [],h => some h
  | c :: cs,h => do run x cs (← step x h c)

inductive Trace (x : Context) : List Command → World → World → Prop where
  | nil : Trace x [] h h
  | cons : Step x h c u → Trace x cs u t → Trace x (c :: cs) h t

theorem trace (ok : run x cs h = some t) : Trace x cs h t := by
  induction cs generalizing h with
  | nil => cases ok; exact .nil
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨_,done,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped done) (ih tail)

def execute (p : Program) : Option World := do
  let (x,h) ← create p.names p.pattern
  run x p.commands h

def check (p : Program) := (execute p).isSome

def Verified (p : Program) : Prop :=
  ∃ x h t, Created p.names p.pattern x h ∧ Trace x p.commands h t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : execute p with
  | none => rw [hr] at ok; cases ok
  | some t =>
    obtain ⟨⟨x,h⟩,init,tail⟩ := Assign.bind_some_iff.mp hr
    exact ⟨x,h,t,created init,trace tail⟩

end JsProof.Test262.RegExpStickyChain
