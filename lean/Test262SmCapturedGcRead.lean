import Test262AsyncFromSyncSyntax
import Test262NumeralLex

/-!
The captured and shadowing bindings are distinct. The postfix operators, return, yield and implicit semicolon after the closure each honor line terminators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCapturedGc
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish numberToken)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<', '=' :: tail => some (.symbol (.word "<="),tail)
  | '<', '!' :: _ | '<','<' :: _ => none
  | '<', _ => some (.symbol (.word "<"),cs)
  | '?', '?' :: _ | '?', '.' :: _ => none
  | '?', _ => some (.symbol (.word "?"),cs)
  | _, _ => Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan piece (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "captured-gc" "unsupported token"
  | some ts => .ok ts

theorem scanned {s : String} {ts} (ok : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned piece false (bytes s) ts := by
  unfold lex at ok
  split at ok
  next => cases ok
  next found => cases ok; exact Numeral.Scanner.Stream.sound found

structure Program where
  count : Nat
  wide : Nat
  narrow : Nat
  first : Nat
  second : Nat
  third : Nat
  deriving Repr, Lean.ToExpr

def natural (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 512)
  pure (n,ts)

def post (name : String) (ts : Tokens) : Option Tokens := do
  take [.increment] (← tight (← take [.word name] ts))

def recursive (name : String) (bindings : List Lexeme) (ts : Tokens) :
    Option (Nat × Tokens) := do
  let ts ← take [.word "function",.word name,.lp,.word "x",.rp,.lc,.word "var"] ts
  let ts ← take [.semi,.word "return"] (← take bindings ts)
  let ts ← take [.word "x",.word "<=",.number 0,.word "?",.number 0,.colon,
    .word name,.lp,.word "x",.minus,.number 1,.rp,.semi,.rc,.word name,.lp] (← tight ts)
  let (depth,ts) ← natural ts
  pure (depth,← take [.rp,.semi] ts)

def probe (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "$262",.dot,.word "gc",.lp,.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "foo",.lp,.rp,.comma] ts
  let (n,ts) ← numberToken ts
  pure (n,← take [.rp,.semi] ts)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "foo",.semi,.word "function",.star,.word "gen",.lp,.rp,.lc,
    .word "var",.word "x",.eq,.number 0,.semi,.word "foo",.eq,.word "function",.lp,.rp,.lc,
    .word "return"] ts
  let ts ← finish (← take [.semi,.rc] (← post "x" (← tight ts)))
  let (n,ts) ← natural (← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
    .word "i",.word "<"] ts)
  let ts ← take [.semi,.increment,.word "i",.rp,.word "yield"] ts
  let ts ← take [.semi,.rc,.word "var",.word "j",.eq,.number 0,.semi,
    .word "for",.lp,.word "var",.word "i",.word "of",.word "gen",.lp,.rp,.rp,
    .word "assert",.dot,.word "sameValue",.lp,.word "i",.comma] (← post "x" (← tight ts))
  let ts ← take [.rp,.semi] (← post "j" ts)
  let (wide,ts) ← recursive "f1" [.word "a",.comma,.word "b",.comma,.word "c",.comma,
    .word "d",.comma,.word "e",.comma,.word "f",.comma,.word "g"] ts
  let (narrow,ts) ← recursive "f2" [.word "a",.eq,.word "x",.comma,.word "b",.eq,.word "x"] ts
  let (a,ts) ← probe ts
  let (b,ts) ← probe ts
  let (c,[]) ← probe ts | none
  pure ⟨n,wide,narrow,a,b,c⟩

end JsProof.Test262.SmCapturedGc
