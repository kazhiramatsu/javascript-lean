import Test262StringSplitProbeObserve

/-! Consecutive split calls evaluate the receiver once and reuse its
identity. Each call allocates its own result and carries the heap of
the final observation to the next call. No global declaration or
intrinsic modified by this fragment is read via a free variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500

namespace JsProof.Test262.StringSplitProbe
open Objects
open Values (Text)
open StringScripts (World)
open StringSplit (Created Dense Compared Applied)

inductive Bound where
  | constant (n : Nat)
  | subject
  deriving Repr, Lean.ToExpr

def Bound.holds (h : World) (r : Objects.Value) (n : Nat) : Bound → Bool
  | .constant k => decide (n = k)
  | .subject => match StringCalls.contents h r with
    | some s => decide (n = s.length)
    | none => false

inductive Sized (h : World) (r : Objects.Value) (n : Nat) : Bound → Prop where
  | constant : Sized h r n (.constant n)
  | subject : StringCalls.contents h r = some s → n = s.length → Sized h r n .subject

theorem sized (ok : Bound.holds h r n b = true) : Sized h r n b := by
  cases b with
  | constant =>
    obtain rfl := of_decide_eq_true ok
    exact .constant
  | subject =>
    rw [Bound.holds] at ok
    split at ok
    next s hit => exact .subject hit (of_decide_eq_true ok)
    next => cases ok

inductive Observation where
  | whole (test : StringSplit.Expected)
  | sample (length : Bound) (fields : Samples)
  deriving Repr, Lean.ToExpr

def observe (h : World) (i : ObjectId) (r : Objects.Value) (xs : List Text) :
    Observation → Option World
  | .whole test => if StringSplit.compare h i r xs test then some h else none
  | .sample b fields => if b.holds h r xs.length then inspect r i fields h else none

inductive Observed (h : World) (i : ObjectId) (r : Objects.Value) (xs : List Text) :
    Observation → World → Prop where
  | whole : Compared h i r xs test → Observed h i r xs (.whole test) h
  | sample : Sized h r xs.length b → Inspected r i fields h t →
      Observed h i r xs (.sample b fields) t

theorem observed (ok : observe h i r xs obs = some t) : Observed h i r xs obs t := by
  cases obs with
  | whole =>
    rw [observe] at ok
    split at ok
    next eq => cases ok; exact .whole (StringSplit.compared eq)
    next => cases ok
  | sample =>
    rw [observe] at ok
    split at ok
    next eq => exact .sample (sized eq) (inspected ok)
    next => cases ok

structure Call where
  args : List Expr
  test : Observation
  deriving Repr, Lean.ToExpr

def run (r : Objects.Value) : List Call → World → Option World
  | [],h => some h
  | c :: more,h => do
    let (xs,t) ← StringSplit.apply h r (.plain (sep c.args)) (limit c.args)
    let (i,w) ← StringSplit.create t xs
    let u ← observe w i r xs c.test
    run r more u

inductive Ran (r : Objects.Value) : List ObjectId → List Call → World → World → Prop where
  | nil : Ran r prev [] h h
  | cons : Called h r c.args xs t → Created t xs i w →
      (∃ o, w.node i = some o ∧ Dense o xs) →
      Arrays.Classifies (marked i prev) w (.object i) (.normal true) →
      Observed w i r xs c.test u → Ran r (i :: prev) more u final →
      Ran r prev (c :: more) h final

theorem ran (hit : run r calls h = some u) (prev : List ObjectId) : Ran r prev calls h u := by
  induction calls generalizing h prev with
  | nil => cases hit; exact .nil
  | cons c more ih =>
    obtain ⟨⟨xs,t⟩,app,tail⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,w⟩,alloc,next⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp next
    have fresh := StringSplit.created alloc
    exact .cons (called (StringSplit.applied app)) fresh (StringSplit.unchanged fresh)
      (branded fresh prev) (observed read) (ih rest _)

structure Program where
  receiver : StringCalls.Input
  target : StringSplit.Target
  first : Call
  more : List Call
  deriving Repr, Lean.ToExpr

def execute (p : Program) : Option World := do
  let (r,h) ← p.receiver.eval StringSplit.initial
  let t ← StringSplit.borrow h r p.target
  run r (p.first :: p.more) t

def check (p : Program) : Bool := (execute p).isSome

def Verified (p : Program) :=
  ∃ r h t u, p.receiver.eval StringSplit.initial = some (r,h) ∧
    StringSplit.Borrow h r p.target t ∧ Ran r [] (p.first :: p.more) t u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases eq : execute p with
  | none => rw [check,eq] at ok; cases ok
  | some u =>
    obtain ⟨⟨r,h⟩,ev,rest⟩ := Assign.bind_some_iff.mp eq
    obtain ⟨t,bind,hit⟩ := Assign.bind_some_iff.mp rest
    exact ⟨r,h,t,u,ev,StringSplit.borrowed bind,ran hit []⟩

end JsProof.Test262.StringSplitProbe
