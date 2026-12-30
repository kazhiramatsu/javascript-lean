import Test262RegExpStickyTableLoop

/-! Project each helper call onto its fresh literal and local data
only. The helper returns no object, has no mutable free variables and
leaks no receiver. A call keeps its own heap for the entire sweep. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpStickyTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World getter)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)
open RegExpExecArguments (read Saw saw)
open RegExpMatchReject (put written)
open RegExpSteps (ops)
open RegExpModifier (Source createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open Objects.RegExpContext (CursorWrite cursor_write)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)

structure Row where
  source : Source
  subject : Text
  expected : List Expect
  deriving Lean.ToExpr

structure Program where
  helper : String
  rows : List Row
  deriving Lean.ToExpr

def fnId := RegExpModifier.initial.heap.nodes.length

def ready (helper : String) : StringFlags.Realm :=
  let h := RegExpModifier.initial.heap
  let global := ((h.node globalId).getD {}).put (key helper)
    (.data (.object fnId) true true false)
  let u := (h.allocate (StringScripts.proto functionPrototype)).2.setNode globalId global
  ⟨u,{}⟩

def binding (helper : String) : RegExpMatch.Lookup := ⟨globalId,key helper,.object fnId⟩

def call (name : String) (x : Row) : Option World := do
  let r := ready name
  if (binding name).check r.heap then
    let (lit,rx,u) ← createRx r x.source
    if (lit.rule.sticky && Strings.allowed x.subject) &&
        decide (x.expected.length = x.subject.length + 1 ∧ x.expected.length < Arrays.maxLength) then
      loop lit.rule rx x.subject u.heap 0 x.expected
    else none
  else none

def Called (name : String) (x : Row) (t : World) :=
  ∃ lit rx u, (binding name).Read (ready name).heap ∧ Entered (ready name) x.source lit rx u ∧
    lit.rule.sticky = true ∧ Text.Representable x.subject ∧
    x.expected.length = x.subject.length + 1 ∧ x.expected.length < Arrays.maxLength ∧
    Swept lit.rule rx x.subject u.heap 0 x.expected t

theorem called (ok : call name x = some t) : Called name x t := by
  unfold call at ok
  dsimp only at ok
  split at ok
  next got =>
    obtain ⟨⟨lit,rx,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next good =>
      obtain ⟨flag,bounds⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨sticky,text⟩ := Bool.and_eq_true_iff.mp flag
      have valid := Strings.allowed_iff.mp text
      obtain ⟨size,small⟩ := of_decide_eq_true bounds
      exact ⟨lit,rx,u,RegExpMatch.Lookup.read got,entered made,sticky,valid,size,small,
        swept sticky valid rest⟩
    next => cases rest
  next => cases ok

theorem Called.coverage (trace : Called name x t) :
    ∃ lit rx u, Entered (ready name) x.source lit rx u ∧ lit.rule.sticky = true ∧
      ∀ k ≤ x.subject.length, ∃ h b e, entry x.expected k = some e ∧
        Step lit.rule rx x.subject h k e b := by
  obtain ⟨lit,rx,u,_,made,flag,_,len,_,done⟩ := trace
  refine ⟨lit,rx,u,made,flag,?_⟩
  intro k bound
  have all := done.covers k (by rw [len];exact Nat.lt_succ_of_le bound)
  obtain ⟨a,b,e,atIndex,run⟩ := all
  rw [Nat.zero_add] at run
  exact ⟨a,b,e,atIndex,run⟩

def trial (name : String) (x : Row) := (call name x).isSome

def check (p : Program) := p.rows.all (trial p.helper)

inductive Calls (name : String) : List Row → Prop where
  | done : Calls name []
  | more : Called name x t → Calls name xs → Calls name (x::xs)

def Verified (p : Program) := Calls p.helper p.rows

theorem next (r : Row) (p : Program) (one : trial p.helper r = true) (rest : check p = true) :
    check ⟨p.helper,r::p.rows⟩ = true := by
  change (trial p.helper r && check p) = true
  rw [one,rest]
  rfl

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | mk name rows =>
    induction rows with
    | nil => exact Calls.done
    | cons x xs ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      change trial name x = true at head
      unfold trial at head
      cases eq : call name x with
      | none => rw [eq] at head;cases head
      | some => exact Calls.more (called eq) (ih tail)

end JsProof.Test262.RegExpStickyTable
