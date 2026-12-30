import Test262SmGeneratorSyntaxGoal
import ObjectHasInstanceWalk

/-!
Contract for the pinned non262-strict-shell.js script, with the original strict-first ordering and a separate function-code or direct-eval goal for each check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

-- Every dynamic code argument is a cooked string, separately lexed
-- under its own grammar. Never splice its bytes into the outer tokens.
def decrement := Lexeme.word "#--"

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '-','-'::'>'::_ => none
  | '-','-'::rest => some (.symbol decrement,rest)
  | _,_ => SmGeneratorSyntax.piece line c cs

def tokens (s : Text) : Option Tokens := do
  guard (s.all (fun u => u < 128))
  let cs := SmGeneratorSyntax.code s
  guard (cs.map Char.toNat = s)
  Numeral.Scanner.Stream.scan read (s.length+1) false cs

def Spelled (s : Text) (ts : Tokens) :=
  s.all (fun u => u < 128) = true ∧ (SmGeneratorSyntax.code s).map Char.toNat = s ∧
    Numeral.Scanner.Stream.Scanned read false (SmGeneratorSyntax.code s) ts

theorem spelled {s ts} (ok : tokens s = some ts) : Spelled s ts := by
  obtain ⟨_,a,b⟩ := unpack ok
  obtain ⟨_,eq,tail⟩ := unpack b
  refine ⟨guarded a,?_,Numeral.Scanner.Stream.sound tail⟩
  by_cases h : (SmGeneratorSyntax.code s).map Char.toNat = s
  · exact h
  · rw [guard,ite_eq_right h] at eq; cases eq

inductive Probe where
  | parse | failed | normally | raised | trueValue
  deriving Repr, Lean.ToExpr, DecidableEq

def Probe.evaluates : Probe → Bool
  | .parse | .failed => false
  | _ => true

structure Row where
  code : Text
  lenient : Probe
  strict : Option Probe
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def directive : Text := ascii "'use strict'; "

def probe : Tokens → Option (Probe × Tokens)
  | ⟨.word "parsesSuccessfully",_⟩::ts => some (.parse,ts)
  | ⟨.word "parseRaisesException",_⟩::ts => do
      pure (.failed,← take [.lp,.word "SyntaxError",.rp] ts)
  | ⟨.word "completesNormally",_⟩::ts => some (.normally,ts)
  | ⟨.word "raisesException",_⟩::ts => do
      pure (.raised,← take [.lp,.word "SyntaxError",.rp] ts)
  | ⟨.word "returns",_⟩::ts => do
      pure (.trueValue,← take [.lp,.word "true",.rp] ts)
  | _ => none

def call (ts : Tokens) : Option (Row × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (row,rest) ← match take [.word "testLenientAndStrict",.lp] ts with
    | some more => do
        let (s,t) ← textToken more
        let (l,t) ← probe (← take [.comma] t)
        let (r,t) ← probe (← take [.comma] t)
        pure (Row.mk s l (some r),t)
    | none => do
        let (p,t) ← probe ts
        let (s,t) ← textToken (← take [.lp] t)
        pure (Row.mk s p none,t)
  let tail ← take [.rp,.comma,.word "true",.rp] rest
  pure (row,← finish tail)

def rows : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (r,ts) ← call ts
    pure (r::(← rows n ts))

def parse (ts : Tokens) : Option Program := rows (ts.length+1) ts

structure Request where
  code : Text
  test : Probe

def Row.requests (r : Row) : List Request :=
  match r.strict with
  | none => [⟨r.code,r.lenient⟩]
  | some s => [⟨directive ++ r.code,s⟩,⟨r.code,r.lenient⟩]

abbrev Oracle := Request → Option Bool

-- '&&' is a real short circuit. A false first predicate is not a
-- successful observation of the second predicate.
def invoke (f : Oracle) (r : Row) : Option Bool := do
  match r.strict with
  | none => f ⟨r.code,r.lenient⟩
  | some p =>
    if ← f ⟨directive ++ r.code,p⟩ then f ⟨r.code,r.lenient⟩ else pure false

theorem shortCircuit {f : Oracle} {s l p}
    (fails : f ⟨directive ++ s,p⟩ = some false) :
    invoke f ⟨s,l,some p⟩ = some false := by
  exact GeneratorMeta.repack fails rfl

theorem invoke_iff {f : Oracle} {r : Row} :
    invoke f r = some true ↔ ∀ req ∈ r.requests, f req = some true := by
  obtain ⟨s,l,_|p⟩ := r
  · constructor
    · intro h r mem
      cases mem with
      | head => exact h
      | tail _ m => cases m
    · intro ok
      exact ok _ (.head _)
  · constructor
    · intro ok
      obtain ⟨b,h,k⟩ := unpack ok
      cases b
      · cases k
      · intro req m
        cases m with
        | head => exact h
        | tail _ past =>
          cases past with
          | head => exact k
          | tail _ none => cases none
    · intro ok
      have h := ok _ (.head _)
      have k := ok _ (.tail _ (.head _))
      exact GeneratorMeta.repack h k

def accept (f : Oracle) (r : Row) : Bool :=
  match invoke f r with
  | some true => true
  | _ => false

theorem accept_iff {f r} : accept f r = true ↔ invoke f r = some true := by
  unfold accept
  cases invoke f r with
  | none => decide
  | some b => cases b <;> decide

end JsProof.Test262.SmStrictSyntax
