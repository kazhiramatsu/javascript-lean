import Test262TypedViewEntries
import Test262TypedViewObserve

/-! Sequences of unshared resizes, definitions and comparisons.
All commands carry one block forward. The full-range observer is
a fifth identity, distinct from the named writable views. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TypedDefineSeries
open Values Objects TypedViewPlan TypedViewWrite
open TypedArrays (Element)
open IteratorResize (Region Buffer Image)
open TypedViewDefine (Applied)
open TypedViewEntries (Input)
open Resizable (Block Resize)

inductive Response where
  | normal | typeError | rangeError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Command where
  | change (size : Nat)
  | observe (expected : List Nat)
  | put (slot : Slot) (index value : Nat) (expected : Response)
  deriving Repr, Lean.ToExpr

structure Context where
  many : Bool
  layout : Layout
  deriving Repr, Lean.ToExpr

structure Program where
  context : Context
  commands : List Command
  deriving Repr, Lean.ToExpr

def full : Region := ⟨0,none⟩

def observer (e : Element) (le : Bool) (b : Block) :=
  TypedViewObserve.aliasView 4 (sample .tracking full e le b)

def next (views : Layout) (s : Buffer) : Command → Option Buffer
  | .change n => if n ≤ 8 then some (s.after n) else none
  | .observe xs => if TypedViewObserve.check full s xs then some s else none
  | .put x i v expect => do
    let r ← locate views x
    guard (decide (i < 10) && decide (v < 21))
    if i < count r s then
      guard (decide (expect = .normal))
      return IteratorStable.setCell s (r.offset+i) v
    else
      guard (decide (expect = .typeError))
      return s

def run (views : Layout) : Buffer → List Command → Bool
  | _,[] => true
  | s,c :: cs =>
    match next views s c with
    | none => false
    | some t => run views t cs

def check (p : Program) : Bool := valid p.context.layout && run p.context.layout zero p.commands

def Converted (i : Nat) : Prop :=
  NumberText.render (.ofNat i) = some ((Nat.toDigits 10 i).map Char.toNat)

inductive Step (ctx : Context) (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Command → Buffer → Block → Prop where
  | resize :
      TypedGetter.Exact (n*e.bytes) → Resize 0 b (n*e.bytes) true (true,c) →
      Step ctx e le s b (.change n) (s.after n) c
  | compare :
      TypedViewObserve.Observed (observer e le b) xs →
      Step ctx e le s b (.observe xs) s b
  | refuse :
      locate ctx.layout x = some r → Converted i → Input e i v ctx.many →
      Applied x r e le b i v false b →
      Step ctx e le s b (.put x i v .typeError) s b
  | write :
      locate ctx.layout x = some r → Converted i → Input e i v ctx.many →
      Applied x r e le b i v true c → (r.offset+i+1)*e.bytes ≤ b.size →
      Step ctx e le s b (.put x i v .normal) (IteratorStable.setCell s (r.offset+i) v) c

inductive Steps (ctx : Context) (e : Element) (le : Bool) :
    Buffer → Block → List Command → Prop where
  | stop : Image e le s b → Steps ctx e le s b []
  | more : Image e le s b → Step ctx e le s b op t c → Steps ctx e le t c rest →
      Steps ctx e le s b (op :: rest)

def Verified (p : Program) : Prop :=
  ∀ (e : Element) (le : Bool), Opened p.context.layout e le ∧
    Resizable.Initialized 4 (full.view e) (first e) (observer e le (first e)).record ∧
    Steps p.context e le zero (first e) p.commands

end JsProof.Test262.TypedDefineSeries
