import Test262OperatorTableRead

/-!
Recognize one or two nested loops ending in assert.sameValue or
a guarded throw. Math.pow on primitive Numbers and ** share exactly
the same Number::exponentiate operation. No conversion hooks run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable
open Values

namespace Read
open ProtoRealm.Read (take)

def operation (ts : Tokens) : Option (Ref × Ref × Tokens) := do
  if let some t := take [.word "Math",.dot,.word "pow",.lp] ts then
    let (a,t) ← ref t
    let (b,t) ← ref (← take [.comma] t)
    return (a,b,← take [.rp] t)
  let (a,t) ← ref ts
  let (b,t) ← ref (← take [.word "**"] t)
  return (a,b,t)

def expression : Tokens → Option (Ref × Ref × Tokens)
  | ⟨.lp,_⟩ :: t => do
    let (a,b,t) ← operation t
    return (a,b,← take [.rp] t)
  | t => operation t

def message : Reader Message
  | ⟨.comma,_⟩ :: ⟨.str before,_⟩ :: ⟨.plus,_⟩ :: t => do
    let (a,t) ← ref t
    let ⟨.plus,_⟩ :: ⟨.str sep,_⟩ :: ⟨.plus,_⟩ :: t := t | none
    let (b,t) ← ref t
    let ⟨.plus,_⟩ :: ⟨.str after,_⟩ :: t := t | none
    return (.pair before a sep b after,t)
  | ⟨.comma,_⟩ :: ⟨.str text,_⟩ :: t => some (.literal text,t)
  | ⟨.comma,_⟩ :: t => do
    let (a,t) ← ref t
    if let ⟨.rp,_⟩ :: _ := t then return (.numeric a,t)
    let ⟨.plus,_⟩ :: ⟨.str sep,_⟩ :: ⟨.plus,_⟩ :: t := t | none
    let (b,t) ← ref t
    return (.pair [] a sep b [],t)
  | t => some (.omitted,t)

def assertion (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (a,b,t) ← expression t
  let (n,t) ← value (← take [.comma] t)
  let (m,t) ← message t
  return (⟨a,b,n,.same m⟩,← take [.rp,.semi] t)

def termEnd : Tokens → Option Tokens
  | ⟨.str _,_⟩ :: t => some t
  | t => do return (← ref t).2

-- Early syntax errors in an untaken branch still invalidate a Script.
-- Require a complete sum of string literals and references.
def diagnostic : Nat → Tokens → Option Tokens
  | 0,_ => none
  | fuel+1,t => do
    let t ← termEnd t
    if let ⟨.plus,_⟩ :: rest := t then return ← diagnostic fuel rest
    return ← take [.rp,.semi,.rc] t

def guardThrow (ts : Tokens) : Option (Trial × Tokens) := do
  let (a,b,t) ← expression (← take [.word "if",.lp] ts)
  let (n,t) ← value (← take [.word "!=="] t)
  let ⟨.word "new",false⟩ :: t ← take [.rp,.lc,.word "throw"] t | none
  let t ← take [.word "Test262Error",.lp] t
  return (⟨a,b,n,.strict⟩,← diagnostic t.length t)

def trial : Reader Trial
  | t@(⟨.word "if",_⟩ :: _) => guardThrow t
  | t => assertion t

end Read

def parse (ts : Tokens) : Option Program := do
  let (steps,t) ← Read.initial ts.length ts
  let (l,t) ← Read.loop t
  if let ⟨.word "for",_⟩ :: _ := t then
    let (r,t) ← Read.loop t
    let (trial,t) ← Read.trial t
    let [] ← ProtoRealm.Read.take [.rc,.rc] t | none
    return ⟨steps,[l,r],trial⟩
  let (trial,t) ← Read.trial t
  let [] ← ProtoRealm.Read.take [.rc] t | none
  return ⟨steps,[l],trial⟩

def probe (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ BinaryScript.Lex.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Complete p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,
    BinaryScript.lexed lex,parsed,checked.mp ok⟩

-- Tie a successful check to a nonempty set of actual operand pairs.
-- The last clause applies to every selected tuple, including tuples
-- whose actual outcome is NaN. No approximation can enter a proof.
theorem operands {p : Program} (ok : check p = true) :
    ∃ s, Initialized p.initial [] s ∧ (∃ d, Path s p.loops [] d) ∧
      ∀ d, Path s p.loops [] d →
        ∃ x y n, p.trial.base.get s d = some x ∧ p.trial.exponent.get s d = some y ∧
          ¬ NumberExponent.Approximation x y ∧ NumberExponent.run x y = some n ∧
          p.trial.goal.Holds s d n p.trial.expected := by
  obtain ⟨s,init,runs⟩ := checked.mp ok
  refine ⟨s,init,runs.nonempty,?_⟩
  intro d path
  have pass := runs.at_path path
  obtain ⟨x,y,n,a,b,eq,result⟩ := pass
  exact ⟨x,y,n,a,b,Trial.fixed (runs.at_path path) a b,eq,result⟩

end JsProof.Test262.OperatorTable
