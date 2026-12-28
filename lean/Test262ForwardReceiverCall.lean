import Test262ForwardReceiverTerms

/-! The wrapper invocations contain only an expression statement.
A constructor returns its newly allocated this, while the inner target
uses its own thisArg. No alias or global declaration can be introduced
by the nested eval expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardReceiver
open BoundInvocation (Input Reader identifier scalar)

def argValue : Reader Argument
  | .rp :: rest => some (.direct .undef,rest)
  | .word "void" :: .number 0 :: .rp :: rest => some (.direct .undef,rest)
  | ts => do
    if let some (v,.rp :: rest) := scalar ts then return (.direct v,rest)
    let .word x :: .rp :: rest := ts | none
    guard (identifier x)
    return (.reference x,rest)

def method : Reader Method
  | .dot :: .word "call" :: .lp :: ts => some (.call,ts)
  | .dot :: .word "apply" :: .lp :: ts => some (.apply,ts)
  | _ => none

def invoke (held : Option Target) (ts : Input) : Option (Invocation × Input) := do
  let (t,after) ← target held ts
  let (op,more) ← method after
  let (arg,tail) ← argValue more
  return (⟨op,t,arg,.direct,none⟩,tail)

def innerCall (ts : Input) : Option (Invocation × Input) := do
  let (op,tail) ← invoke none ts
  match tail with
  | .semi :: .rc :: rest | .rc :: rest => return (op,rest)
  | _ => none

def factory (x : String) (ts : Input) : Option (Invocation × Input) := do
  let (op,.word "var" :: .word y :: .eq :: .word "new" :: .word z :: rest) ←
    innerCall ts | none
  guard (x == z)
  match rest with
  | .lp :: .rp :: .semi :: tail | .semi :: tail =>
    return ({ op with context := .construct x y },tail)
  | _ => none

def iife (x : String) (ts : Input) : Option (Invocation × Input) := do
  let (op,.rp :: .lp :: .rp :: .semi :: tail) ← innerCall ts | none
  return ({ op with context := .iife x },tail)

def evaluated (body : Values.Text) : Option Invocation := do
  let (op,remaining) ← invoke none (← inner body)
  match remaining with
  | [] | [.semi] => return { op with context := .eval }
  | _ => none

def statement (held : Option Target) : Reader Invocation
  | .word "function" :: .word x :: .lp :: .rp :: .lc :: ts => do
    guard held.isNone
    factory x ts
  | .lp :: .word "function" :: .word x :: .lp :: .rp :: .lc :: ts => do
    guard held.isNone
    iife x ts
  | .word "eval" :: .lp :: .str body :: .rp :: .semi :: ts => do
    guard held.isNone
    return (← evaluated body,ts)
  | .word "var" :: .word x :: .eq :: ts => do
    let (op,.semi :: tail) ← invoke held ts | none
    return ({ op with result := some x },tail)
  | ts => do
    let (op,.semi :: tail) ← invoke held ts | none
    return (op,tail)

def inScope (p : Program) :=
  match p.invoke.arg with
  | .direct _ => true
  | .reference x =>
    match p.subject with
    | some (y,_) => decide (x = y)
    | none => false

theorem resolved {p : Program} {x : String} (ok : inScope p = true)
    (namedArg : p.invoke.arg = .reference x) :
    ∃ initial, p.subject = some (x,initial) := by
  rw [inScope,namedArg] at ok
  cases got : p.subject with
  | none => rw [got] at ok; cases ok
  | some pair =>
    obtain ⟨y,s⟩ := pair
    rw [got] at ok
    have eq : x = y := of_decide_eq_true ok
    cases eq
    exact ⟨s,rfl⟩

end JsProof.Test262.ForwardReceiver
