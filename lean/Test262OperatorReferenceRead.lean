import Test262RuntimeLex
import Test262Source

/-!
Closed programs with assertion and branch conditions taken from the
source. Preserve message text and disallow line breaks after throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorReference
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Values (Text)

def lex (source : String) : Result Tokens :=
  match Runtime.Lex.scan false (source.utf8ByteSize+1) false (bytes source) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported symbol or computed read syntax"

theorem lexed {source ts} (ok : lex source = .ok ts) :
    Runtime.Lex.Scanned false false (bytes source) ts := by
  unfold lex at ok
  split at ok
  next h => cases ok; exact Runtime.Lex.scan_sound h
  next => cases ok

inductive Term where
  | ref | negate | twice
  deriving Repr, Lean.ToExpr

structure Check where
  term : Term
  expected : Bool
  message : Text
  deriving Repr, Lean.ToExpr

structure Branch where
  first : Check
  second : Check
  guard1 : Term
  fail1 : Text
  guard2 : Term
  expected : Bool
  message : Text
  fail2 : Text
  deriving Repr, Lean.ToExpr

inductive Base where
  | null | undef
  deriving Repr, Lean.ToExpr

structure Read where
  base : Base
  poison : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | symbol (b : Branch)
  | reads (a b : Read)
  deriving Repr, Lean.ToExpr

namespace Decode

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,⟨t,_⟩::ts => if k = t then take ks ts else none
  | _,_ => none

def term : Tokens → Option (Term × Tokens)
  | ⟨.word "sym",_⟩::ts => some (.ref,ts)
  | ⟨.bang,_⟩ :: ⟨.word "sym",_⟩ :: ts => some (.negate,ts)
  | ⟨.bang,_⟩ :: ⟨.bang,_⟩ :: ⟨.word "sym",_⟩ :: ts => some (.twice,ts)
  | _ => none

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def check (ts : Tokens) : Option (Check × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (v,⟨.comma,_⟩::⟨.word b,_⟩::⟨.comma,_⟩::⟨.str msg,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::rest) ←
    term ts | none
  some (⟨v,← boolean b,msg⟩,rest)

def failure : Tokens → Option (Text × Tokens)
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ ::
    ⟨.lp,_⟩ :: ⟨.str msg,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: rest => some (msg,rest)
  | _ => none

def symbol (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "sym",.eq,.word "Symbol",.lp,.rp,.semi] ts
  let (a,ts) ← check ts
  let (b,ts) ← check ts
  let ts ← take [.word "if",.lp] ts
  let (g1,ts) ← term ts
  let ts ← take [.rp,.lc] ts
  let (fail1,ts) ← failure ts
  let ts ← take [.rc,.word "else",.word "if",.lp] ts
  let (g2,ts) ← term ts
  let ts ← take [.rp,.lc,.word "assert",.lp] ts
  let ⟨.word expected,_⟩ :: ⟨.comma,_⟩ :: ⟨.str message,_⟩ :: ts := ts | none
  let ts ← take [.rp,.semi,.rc,.word "else",.lc] ts
  let (fail2,[⟨.rc,_⟩]) ← failure ts | none
  some (.symbol ⟨a,b,g1,fail1,g2,← boolean expected,message,fail2⟩)

def read (ts : Tokens) : Option (Read × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "var",.word "base",.eq] ts
  let ⟨.word n,_⟩ :: ts := ts | none
  let base ← (match n with
    | "undefined" => some Base.undef
    | "null" => some Base.null
    | _ => none)
  let ts ← take [.semi,.word "var",.word "prop",.eq,.lc,.word "toString",.colon,
    .word "function",.lp,.rp,.lc] ts
  let (msg,ts) ← failure ts
  let ts ← take [.rc,.rc,.semi,.word "base",.lb,.word "prop",.rb,.semi,.rc,.rp,.semi] ts
  some (⟨base,msg⟩,ts)

end Decode

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => Decode.symbol ts
  | _ => do
    let (a,rest) ← Decode.read ts
    let (b,[]) ← Decode.read rest | none
    some (.reads a b)

end JsProof.Test262.OperatorReference
