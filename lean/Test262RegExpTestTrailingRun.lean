import Test262RegExpTestTrailingCall

/-! Calls share one realm. A function call has a fresh literal and
a boolean parameter. Its middle declaration is a primitive string
concatenation whose length is determined by the repetition count. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTestTrailing
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)
open RegExpGreedyTail (Chunk rule)
open RegExpSteps (ops)
open RegExpMatchReject (put written)
open RegExpCursor (Method)
open RegExpContext (inspectExec checked_exec)
open RegExpCore (AnswerId commit commit_iff)
open Objects.RegExpContext (Rule)

structure Probe where
  arg : Chunk
  yes : Nat
  no : Nat
  deriving Lean.ToExpr

structure Call where
  rx : RegExpModifier.Source
  flag : Bool
  deriving Lean.ToExpr

structure Program where
  before : List Probe
  localText : Chunk
  after : List Probe
  calls : List Call
  deriving Lean.ToExpr

def Probe.expect (a : Probe) (flag : Bool) := Values.Datum.number (.ofNat (if flag then a.yes else a.no))

def step (lit : Literal) (i : ObjectId) (flag : Bool) (h : World) (a : Probe) : Option World := do
  let u ← put h i lastKey zero
  let (.normal (some _),t) ← fast lit i a.arg u | none
  if read t i lastKey (a.expect flag) then some t else none

def Step (lit : Literal) (i : ObjectId) (flag : Bool) (h : World) (a : Probe) (t : World) :=
  ∃ u j, Objects.Set ops.setter h i lastKey zero (.object i) ops.fuel (.normal true,u) ∧
    Invoked lit.rule i .test (.text a.arg.text) u (.normal (some j),t) ∧
    lit.rule.Selected a.arg.text (.ofNat 0) (some a.arg.answer) ∧
    Saw t i lastKey (a.expect flag)

theorem stepped (ok : step lit i flag h a = some t) : Step lit i flag h a t := by
  unfold step at ok
  obtain ⟨u,reset,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp next
  split at done
  next j _ =>
    split at done
    next expected =>
      cases done
      exact ⟨u,j,written reset,(tested hit).1,(tested hit).2,saw expected⟩
    next => cases done
  next => cases done

def rows (lit : Literal) (i : ObjectId) (flag : Bool) : World → List Probe → Option World
  | h,[] => some h
  | h,a :: rest => do rows lit i flag (← step lit i flag h a) rest

inductive Steps (lit : Literal) (i : ObjectId) (flag : Bool) : World → List Probe → World → Prop
  | done : Steps lit i flag h [] h
  | more : Step lit i flag h a u → Steps lit i flag u rest t → Steps lit i flag h (a :: rest) t

theorem steps (ok : rows lit i flag h xs = some t) : Steps lit i flag h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons a xs ih =>
    obtain ⟨_,done,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped done) (ih tail)

def run (p : Program) : StringFlags.Realm → List Call → Option StringFlags.Realm
  | r,[] => some r
  | r,c :: cs => do
    let (lit,i,u) ← createRx r c.rx
    let h ← rows lit i c.flag u.heap p.before
    let t ← rows lit i c.flag h p.after
    run p {u with heap := t} cs

inductive Ran (p : Program) : StringFlags.Realm → List Call → StringFlags.Realm → Prop
  | done : Ran p r [] r
  | more : Entered r c.rx lit i u →
    Steps lit i c.flag u.heap p.before h →
    Steps lit i c.flag h p.after t →
    Ran p {u with heap := t} cs y → Ran p r (c :: cs) y

theorem ran (ok : run p r cs = some y) : Ran p r cs y := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    obtain ⟨⟨lit,i,u⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,first,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,second,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (entered made) (steps first) (steps second) (ih tail)

def check (p : Program) :=
  !p.calls.isEmpty && p.localText.complete && p.localText.tail.isEmpty &&
    (run p RegExpModifier.initial p.calls).isSome

def Verified (p : Program) :=
  p.calls.isEmpty = false ∧ p.localText.count ≤ ArraySearch.limit ∧
  Strings.allowed p.localText.text = true ∧ p.localText.text.length = p.localText.size ∧
  ∃ t, Ran p RegExpModifier.initial p.calls t

theorem verified (ok : check p = true) : Verified p := by
  simp only [check,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  obtain ⟨n,valid⟩ := Chunk.valid b
  have size := Chunk.sized p.localText
  have empty : p.localText.tail = [] := by cases h : p.localText.tail <;> rw [h] at c <;> first | rfl | cases c
  rw [empty] at size
  have yes : p.calls.isEmpty = false := by cases e : p.calls.isEmpty <;> rw [e] at a <;> first | rfl | cases a
  refine ⟨yes,n,valid,size,?_⟩
  cases h : run p RegExpModifier.initial p.calls with
  | none => rw [h] at d;cases d
  | some t => exact ⟨t,ran h⟩

end JsProof.Test262.RegExpTestTrailing
