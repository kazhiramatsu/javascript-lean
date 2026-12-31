import ObjectIntlTemporalStyleCombined

/-!
A for-of over the four style strings runs in source order. Simple
plain values bind the baseline before the nested loop. The datetime
script instead has two separate loops followed by their product.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)

def dates := styles.map Request.date
def times := styles.map Request.time
def allPairs := styles.flatMap fun d => styles.map (Request.both d)

def sequence : Shape → List Request
  | .dateTime => dates ++ times ++ allPairs
  | .time => dates ++ styles.flatMap fun t =>
      .time t :: styles.map (fun d => Request.both d t)
  | _ => times ++ styles.flatMap fun d => .date d :: styles.map (Request.both d)

def has (past : List Request) (r : Request) := past.any fun x => decide (x=r)

theorem remember {past r} (yes : has past r = true) : r ∈ past := by
  induction past with
  | nil => cases yes
  | cons x xs ih =>
    rw [has,List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases yes with rfl|later
    · exact .head _
    · exact .tail _ (ih later)

def prior (past : List Request) : Test → Bool
  | .same r => has past r
  | _ => true

def ordered (s : Shape) : List Request → List Request → Bool
  | _,[] => true
  | past,r::rs => prior past (observe s r) && ordered s (r::past) rs

theorem bound (s) : ordered s [] (sequence s) = true := by cases s <;> kernel_rfl

def coverage (rs : List Request) := (dates ++ times ++ allPairs).all (has rs)

theorem exhaustive (s) : coverage (sequence s) = true := by cases s <;> kernel_rfl

theorem present (s : Shape) (r : Request) : r ∈ sequence s := by
  apply remember
  have yes := exhaustive s
  rw [coverage] at yes
  apply (Values.checked_all _ _).mp yes
  apply remember
  cases r with
  | date d => cases d <;> kernel_rfl
  | time t => cases t <;> kernel_rfl
  | both d t => cases d <;> cases t <;> kernel_rfl

structure Count where
  attempts : Nat := 0
  throws : Nat := 0
  equalities : Nat := 0
  includes : Nat := 0
  deriving Repr, Lean.ToExpr, DecidableEq

def counts (s : Shape) : List Request → Count
  | [] => {}
  | r::rs =>
    let earlier := counts s rs
    let next := {earlier with attempts:=earlier.attempts+1}
    match observe s r with
    | .throws => {next with throws:=next.throws+1}
    | .same _ => {next with equalities:=next.equalities+1}
    | .appears tests => {next with includes:=next.includes+tests.length}

def size : Shape → Count
  | .dateTime => ⟨24,0,0,221⟩
  | .time => ⟨24,4,16,24⟩
  | _ => ⟨24,4,16,12⟩

theorem counted (s) : counts s (sequence s) = size s := by cases s <;> kernel_rfl

end JsProof.Objects.Intl.TemporalStyle
