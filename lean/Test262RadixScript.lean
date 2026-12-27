import Test262RadixRead

/-!
Each assertion uses a primitive, the original Number prototype, or
a fresh Number wrapper which cannot escape. A legacy catch block would
also catch its own failure sentinel. Require proof of RangeError *at the
call*, before assignment and before that throw can execute.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix
open Values

inductive Expectation where
  | equal (units : Text)
  | throwsRange
  | caughtRange
  deriving Lean.ToExpr

def Expectation.required : Expectation → Outcome
  | .equal s => .text s
  | .throwsRange | .caughtRange => .range

structure Command where
  target : Target
  argument : Argument
  expectation : Expectation
  deriving Lean.ToExpr

abbrev Program := List Command

def Command.check (c : Command) : Bool :=
  decide (evaluate c.target c.argument = some c.expectation.required)

def Command.Fulfilled (c : Command) : Prop :=
  Resolved c.target ∧
    BoxedBrand.ThisValue .number c.target.heap.extra.slots c.target.receiver (.number c.target.number) ∧
    OutputFor c.target.number c.argument c.expectation.required

theorem Command.checked {c : Command} :
    c.check = true ↔ c.Fulfilled := by
  rw [check,decide_eq_true_eq,evaluate_iff]
  exact Iff.rfl

theorem before_sentinel {x a} (ok : Command.check ⟨x,a,.caughtRange⟩ = true) :
    evaluate x a = some .range ∧ ∀ r, a.offset = .natural r → ¬ Valid r :=
  ⟨of_decide_eq_true ok,(Command.checked.mp ok).2.2⟩

def check (p : Program) : Bool := !p.isEmpty && p.all Command.check

def Verified (p : Program) : Prop := p ≠ [] ∧ ∀ c ∈ p, c.Fulfilled

theorem all_checked {p : Program} :
    p.all Command.check = true ↔ ∀ c ∈ p, c.Fulfilled := by
  induction p with
  | nil => exact ⟨fun _ _ mem => (List.not_mem_nil mem).elim,fun _ => rfl⟩
  | cons c tail ih =>
    rw [List.all_cons,Bool.and_eq_true,Command.checked,ih]
    constructor
    · intro h v mem
      cases mem with
      | head => exact h.1
      | tail _ rest => exact h.2 v rest
    · intro h
      exact ⟨h _ (.head _),fun d hd => h _ (.tail _ hd)⟩

theorem verified {p : Program} : check p = true ↔ Verified p := by
  unfold check Verified
  rw [Bool.and_eq_true,all_checked]
  have present : (!p.isEmpty) = true ↔ p ≠ [] := by
    cases p with
    | nil => exact ⟨(fun h => by cases h),fun h => (h rfl).elim⟩
    | cons => exact ⟨fun _ => List.cons_ne_nil _ _,fun _ => rfl⟩
  rw [present]

namespace Read
open ProtoRealm.Read (take word)

def close : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def equal (t : Tokens) : Option (Command × Tokens) := do
  let (x,a,t) ← call (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let ⟨.comma,_⟩ :: ⟨.str s,_⟩ :: t := t | none
  return (⟨x,a,.equal s⟩,← close t)

def throws (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: t := t | none
  let (x,a,t) ← call t
  return (⟨x,a,.throwsRange⟩,← close (← take [.semi,.rc] t))

def caught (t : Tokens) : Option (Command × Tokens) := do
  let (varName,t) ← word (← take [.word "try",.lc,.word "var"] t)
  guard (Realm.scriptIdentifier varName)
  let (x,a,t) ← call (← take [.eq] t)
  let ⟨.word "new",false⟩ :: t ← take [.semi,.word "throw"] t | none
  let ⟨.str _,_⟩ :: t ← take [.word "Test262Error",.lp] t | none
  let (e,t) ← word (← take [.rp,.semi,.rc,.word "catch",.lp] t)
  guard (identifier e)
  return (⟨x,a,.caughtRange⟩,← take [.rp,.lc,.rc] t)

def command : Reader Command
  | t@(⟨.word "try",_⟩ :: _) => caught t
  | t@(⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ :: _) => throws t
  | t => equal t

def commands : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | k+1,t => do
    let (c,t) ← command t
    return c :: (← commands k t)

end Read

def parse (ts : Tokens) := Read.commands ts.length ts

def probe (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Lex.Scanned false (bytes body) ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,lexed lex,parsed,verified.mp ok⟩

end JsProof.Test262.NumberRadix
