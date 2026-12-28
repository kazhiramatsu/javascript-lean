import Test262RegExpTextCollectAssertion

/-! One synchronous Script. The optional second string binding is only
available in the suffix after its initializer. Its literal has no side
effects. Each assertion keeps the heap of all prior computations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open StringScripts (World)
open RegExpBorrowedText (Header Literal)
open Values (Text)

structure Extra where
  name : String
  subject : Text
  selector : Selector
  deriving Lean.ToExpr

structure Row where
  extra : Option Extra
  literal : Literal
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  header : Header
  body : Steps
  rows : List Row
  deriving Lean.ToExpr

def ready (f : Header) (e : Extra) := {f with textName := e.name,subject := e.subject}

def invoke (p : Steps) (f : Header) (h : World) (r : Row) : Option (ObjectId × World) :=
  match r.extra with
  | none => evaluate f p h r.literal
  | some e => if Strings.allowed e.subject then
      Direct.direct e.subject e.selector h r.literal else none

def Invoked (p : Steps) (f : Header) (h : World) (r : Row) (i : ObjectId) (t : World) :=
  match r.extra with
  | none => Evaluated f p h r.literal i t
  | some e => Text.Representable e.subject ∧
    RegExpBorrowedText.initializeEnv ((h.node RegExpIterator.globalId).getD {}) (ready f e) ∧
    Direct.Evaluated e.subject e.selector h r.literal i t

theorem invoked (ok : invoke p f h r = some (i,t)) : Invoked p f h r i t := by
  unfold invoke at ok
  unfold Invoked
  cases used : r.extra with
  | none => rw [used] at ok;exact evaluated ok
  | some e =>
    rw [used] at ok
    dsimp only at ok
    split at ok
    next yes =>
      exact ⟨Strings.allowed_iff.mp yes,RegExpBorrowedText.initialized _ _,Direct.evaluated ok⟩
    next => cases ok

def step (p : Steps) (f : Header) (h : World) (r : Row) : Option World := do
  let (i,t) ← invoke p f h r
  inspect t i r.expected

def Step (p : Steps) (f : Header) (h : World) (r : Row) (u : World) :=
  ∃ i t, Invoked p f h r i t ∧ Observed t i r.expected u

theorem stepped : RegExpBorrowedText.Sound (step p) (Step p) := by
  intro f h r u ok
  obtain ⟨⟨i,t⟩,call,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨i,t,invoked call,observed done⟩

def run (p : Program) : Option World := do
  let h ← initial p.header
  RegExpBorrowedText.execute (step p.body) p.header h p.rows

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ g h t, RegExpBorrowedText.Installed RegExpProtocol.initial p.header g ∧
    g.nodes.length = arrayId ∧ stock g = some h ∧
    RegExpBorrowedText.Executed (Step p.body) p.header h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : run p with
  | none => rw [result] at ok;cases ok
  | some t =>
    obtain ⟨h,start,steps⟩ := Assign.bind_some_iff.mp result
    obtain ⟨g,install,count,built⟩ := initialized start
    exact ⟨g,h,t,install,count,built,RegExpBorrowedText.executed stepped steps⟩

end JsProof.Test262.RegExpTextCollect
