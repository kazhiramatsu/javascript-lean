import Test262CompletionsLex

/-!
Read exact direct eval calls, assertion operands and optional
messages. The two storage clients are each a single complete Script.
All other clients form a nonempty sequence of immediate comparisons.
No dynamic message can call user code in the admitted fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take textToken)
open GeneratorMeta (ascii)

inductive Sink where
  | direct
  | named (name : String)
  deriving DecidableEq, Lean.ToExpr

inductive Message where
  | absent
  | constant (value : Text)
  | rendered (pre : Text)
  deriving DecidableEq, Lean.ToExpr

structure Assertion where
  text : Text
  expected : Scalar
  sink : Sink
  message : Message
  deriving DecidableEq, Lean.ToExpr

def literal : Reader Scalar
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.bool true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.bool false,ts)
  | ⟨.str u,_⟩ :: ts => some (.text u,ts)
  | ⟨.number n,_⟩ :: ts => if n ≤ 1000 then some (.num n,ts) else none
  | _ => none

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def message (ts : Tokens) : Option (Message × Tokens) := do
  if let some tail := take [.comma] ts then
    let (m,us) ← textToken tail
    pure (.constant m,us)
  else pure (.absent,ts)

def direct (ts : Tokens) : Option (Assertion × Tokens) := do
  let (src,ts) ← textToken (← take (same ++ [.word "eval",.lp]) ts)
  let (v,ts) ← literal (← take [.rp,.comma] ts)
  let (m,ts) ← message ts
  return (⟨src,v,.direct,m⟩,← take [.rp,.semi] ts)

def stored (x : String) (ts : Tokens) : Option Assertion := do
  let (src,ts) ← textToken (← take [.word "var",.word x,.eq,.word "eval",.lp] ts)
  let ts ← take ([.rp,.semi] ++ same ++ [.word x,.comma,.word "undefined"]) ts
  if x = "__evaluated" then
    let (m,ts) ← textToken (← take [.comma] ts)
    let [] ← take [.plus,.word x,.rp,.semi] ts | none
    pure ⟨src,.undef,.named x,.rendered m⟩
  else
    let [] ← take [.rp,.semi] ts | none
    pure ⟨src,.undef,.named x,.absent⟩

def directTail : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ :: _ => none
  | n+1,t :: ts => do
    let (a,us) ← direct (t :: ts)
    return a :: (← directTail n us)

def parse (ts : Tokens) : Option (List Assertion) := do
  match direct ts with
  | some (a,rest) => pure (a :: (← directTail rest.length rest))
  | none =>
    let a ← stored "completion" ts <|> stored "__evaluated" ts
    pure [a]

theorem nonempty {ts cases} (ok : parse ts = some cases) : cases ≠ [] := by
  rw [parse] at ok
  cases head : direct ts with
  | some pair =>
    obtain ⟨a,rest⟩ := pair
    rw [head] at ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    intro nil
    cases nil
  | none =>
    rw [head] at ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    intro nil
    cases nil

end JsProof.Test262.Completions
