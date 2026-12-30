import Test262RegExpCursorStoreLine

/-! Every command uses the object identities captured during setup
and the exact heap returned by the previous instruction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpCursorStore
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open IntrinsicOwn (getOwnDescriptor Fresh)
open RegExpSymbolCall (initial binding)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpSyntax (Literal)

structure Program where
  header : Header
  lines : List Line
  deriving Lean.ToExpr

def execute (p : Header) (f : Frame) : World → List Line → Option World
  | h,[] => some h
  | h,x::xs => do execute p f (← step p f h x) xs

inductive Ran (p : Header) (f : Frame) : World → List Line → World → Prop where
  | done : Ran p f h [] h
  | next : Step p f h x u → Ran p f u xs t → Ran p f h (x::xs) t

theorem ran (hit : execute p f h xs = some t) : Ran p f h xs t := by
  induction xs generalizing h with
  | nil => cases hit;exact .done
  | cons x xs ih =>
    obtain ⟨u,call,tail⟩ := Assign.bind_some_iff.mp hit
    exact .next (stepped call) (ih tail)

def run (p : Program) : Option World := do
  let (f,h) ← setup p.header
  execute p.header f h p.lines

def check (p : Program) := (run p).isSome

def Verified (p : Program) := ∃ f h t, Started p.header f h ∧ Ran p.header f h p.lines t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨f,h⟩,init,steps⟩ := Assign.bind_some_iff.mp hit
    exact ⟨f,h,t,started init,ran steps⟩

end JsProof.Test262.RegExpCursorStore
