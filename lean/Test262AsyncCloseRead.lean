
import Test262AsyncCloseModel
import Test262RuntimeLex

/- Read a complete ordinary async iterable, a one-step for-await consumer
   and both observation reactions. Match the lexical object by binding.
   A fresh object with an equal name remains a distinct identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose
open JsProof.Test262.Runtime (Lexeme)
open Values

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def lexAll (body : String) : Result Tokens :=
  let raw := bytes body
  match Runtime.Lex.scan false (raw.length+1) false raw with
  | none => reject "syntax" "unsupported async close token"
  | some ts => .ok ts

theorem scanned {body : String} {ts : Tokens} (ok : lexAll body = .ok ts) :
    Runtime.Lex.Scanned false false (bytes body) ts := by
  dsimp only [lexAll] at ok
  cases h : Runtime.Lex.scan false ((bytes body).length+1) false (bytes body) with
  | none => rw [h] at ok; cases ok
  | some tokens => rw [h] at ok; cases ok; exact Runtime.Lex.scan_sound h

private def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | _, [] => none
  | k :: ks, t :: rest => if k = t.lexeme then take ks rest else none

private def sameLine (ts : Tokens) : Option Tokens := do
  guard (ts.head?.any (fun t => !t.line))
  return ts

private def named : Reader Text
  | ⟨.lc,_⟩ :: ⟨.word "name",_⟩ :: ⟨.colon,_⟩ :: ⟨.str name,_⟩ :: ⟨.rc,_⟩ :: ts =>
    some (name,ts)
  | _ => none

private def reason (saved : Bool) : Reader Reason
  | ⟨.word "innerError",_⟩ :: ts => do
    guard saved
    return (.saved,ts)
  | ts => do
    let (name,rest) ← named ts
    return (.fresh name,rest)

private def write (counter : Bool) : Reader Bool
  | ⟨.word "closeCount",_⟩ :: ⟨.addEq,_⟩ :: ⟨.number 1,_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard counter
    return (true,ts)
  | ts => some (false,ts)

private def result (saved : Bool) : Reader Return
  | ⟨.word "throw",_⟩ :: ts => do
    let (e,tail) ← reason saved (← sameLine ts)
    return (.throws e,← take [.semi] tail)
  | ⟨.word "return",_⟩ :: ⟨.lc,false⟩ :: ⟨.rc,_⟩ :: ⟨.semi,_⟩ :: ts => some (.object,ts)
  | ⟨.word "return",_⟩ :: ⟨.word "true",false⟩ :: ⟨.semi,_⟩ :: ts => some (.primitive,ts)
  | ⟨.word "return",_⟩ :: ⟨.word "Promise",false⟩ :: ts => do
    let (e,tail) ← reason saved (← take [.dot,.word "reject",.lp] ts)
    return (.rejects e,← take [.rp,.semi] tail)
  | ⟨.word "return",_⟩ :: ⟨.word "new",false⟩ :: ts => do
    return (.pending,← take [.word "Promise",.lp,.word "function",.lp,.rp,.lc,.rc,.rp,.semi] ts)
  | _ => none

private def method (saved counter : Bool) (ts : Tokens) : Option (Property × Tokens) := do
  let (w,ts) ← write counter (← take [.lp,.rp,.lc] ts)
  let (r,ts) ← result saved ts
  return (.method w r,← take [.rc,.comma] ts)

def property (saved counter : Bool) : Reader Property
  | ⟨.word "get",_⟩ :: ⟨.word "return",_⟩ :: ts => do
    let (w,ts) ← write counter (← take [.lp,.rp,.lc] ts)
    let (e,ts) ← reason saved (← sameLine (← take [.word "throw"] ts))
    return (.getter w e,← take [.semi,.rc,.comma] ts)
  | ⟨.word "return",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "function",_⟩ :: ts =>
    method saved counter ts
  | ⟨.word "return",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "Symbol",_⟩ :: ts => do
    return (.symbol,← take [.lp,.rp,.comma] ts)
  | ⟨.word "return",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "true",_⟩ :: ⟨.comma,_⟩ :: ts =>
    some (.flag,ts)
  | ⟨.word "return",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "undefined",_⟩ :: ⟨.comma,_⟩ :: ts =>
    some (.undef,ts)
  | ⟨.word "return",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "null",_⟩ :: ⟨.comma,_⟩ :: ts =>
    some (.null,ts)
  | ⟨.word "return",_⟩ :: ts => method saved counter ts
  | ts => some (.absent,ts)

private def body : Reader Body
  | ⟨.word "break",_⟩ :: ⟨.semi,_⟩ :: ts => some (.stop,ts)
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.str message,_⟩ :: ts => do
    return (.raise message,← take [.rp,.semi] ts)
  | _ => none

private def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

private def same := [Lexeme.word "assert",.dot,.word "sameValue",.lp]

private def expected (saved : Bool) : Reader Expect
  | ⟨.comma,_⟩ :: ⟨.word "innerError",_⟩ :: ts => do
    guard saved
    return (.saved,← message ts)
  | ⟨.dot,_⟩ :: ⟨.word "constructor",_⟩ :: ⟨.comma,_⟩ :: ⟨.word name,_⟩ :: ts => do
    let e ← match name with
      | "TypeError" => some Expect.typeError
      | "Test262Error" => some .testError
      | "Object" => some .ordinary
      | _ => none
    return (e,← message ts)
  | _ => none

private def observer (saved : Bool) : Reader Expect
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ts => do
    let ts ← take [.plus,.word "value",.rp,.semi,.rc,.comma,.word "function",
      .lp,.word "error",.rp,.lc] ts
    expected saved (← take (same ++ [.word "error"]) ts)
  | ts => do
    let ts ← take (same ++ [.word "value",.comma,.word "undefined"]) ts
    return (.success,← message ts)

private def check (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩ :: rest ← take (same ++ [.word name,.comma]) ts | none
  return (n,← message rest)

private def savedError : Reader (Option Text)
  | ⟨.word "const",_⟩ :: ⟨.word "innerError",_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (name,tail) ← named ts
    return (some name,← take [.semi] tail)
  | ts => some (none,ts)

private def writeCounter : Reader Bool
  | ⟨.word "let",_⟩ :: ⟨.word "closeCount",_⟩ :: ts => do
    return (true,← take [.eq,.number 0,.semi] ts)
  | ts => some (false,ts)

def parse (ts : Tokens) : Option Program := do
  let (saved,ts) ← savedError ts
  let (counter,ts) ← writeCounter ts
  let ts ← take [.word "const",.word "asyncIterable",.eq,.lc,.rc,.semi,
    .word "asyncIterable",.lb,.word "Symbol",.dot,.word "asyncIterator",.rb,
    .eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  let ts ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,.word "return"]
    (← sameLine ts)
  let ts ← take [.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon,
    .word "null",.rc,.semi,.rc,.comma] (← sameLine ts)
  let (prop,ts) ← property saved.isSome counter ts
  let ts ← take [.rc,.semi,.rc,.semi,.word "let",.word "iterationCount",.eq,.number 0,.semi,
    .word "const",.word "promise",.eq,.lp,.word "async"] ts
  let ts ← take [.word "function",.lp,.rp,.lc,.word "for",.word "await",.lp,.word "const",
    .word "x",.word "of",.word "asyncIterable",.rp,.lc,.word "iterationCount",.addEq,.number 1,
    .semi] (← sameLine ts)
  let (code,ts) ← body ts
  let ts ← take [.rc,.rc,.rp,.lp,.rp,.semi,.word "promise",.dot,.word "then",.lp,
    .word "function",.lp,.word "value",.rp,.lc] ts
  let (want,ts) ← observer saved.isSome ts
  let (iterations,ts) ← check "iterationCount" ts
  let (writes,ts) ← if counter then do
      let (n,rest) ← check "closeCount" ts
      pure (some n,rest)
    else some (none,ts)
  let ts ← match want with
    | .success => take [.rc,.comma,.word "$DONE",.rp] ts
    | _ => take [.rc,.rp] ts
  let [] ← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts | none
  return ⟨saved,counter,prop,code,want,iterations,writes⟩

end JsProof.Test262.AsyncClose
