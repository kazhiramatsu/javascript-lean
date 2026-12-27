import Test262StringCharLoopRun
import Test262StringLiteralScan

/-! The loop uses one signed counter. The two receiver literals are
read independently and the second substring bound must be i + 1.
The diagnostics have no calls except a literal charAt on this counter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCharLoop
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

def integer : Reader Int
  | .decimal n :: xs => some (.ofNat n,xs)
  | .sign true :: .decimal (n+1) :: xs => some (.negSucc n,xs)
  | _ => none

def header : Reader (String × Int × Int)
  | .word "for" :: .lp :: .word "var" :: .word id :: .gt :: xs => do
    guard (Realm.scriptIdentifier id)
    let (low,.semi :: .word tested :: .logical .coalesce :: tail) ← integer xs | none
    let (high,.semi :: .word updated :: .question :: .rp :: .lc :: rest) ← integer tail | none
    guard (id = tested ∧ id = updated)
    return ((id,low,high),rest)
  | _ => none

def piece (id : String) : Tokens → Option Tokens
  | .text _ :: xs => some xs
  | .word i :: xs
  | .lp :: .word i :: .sign _ :: .decimal _ :: .rp :: xs
  | .lp :: .text _ :: .dot :: .word "charAt" :: .lp :: .word i :: .rp :: .rp :: xs => do
    guard (id = i)
    return xs
  | _ => none

def diagnostic (id : String) : Nat → Tokens → Option Unit
  | _,.rp :: xs => do
    let [.rc] ← blockEnd xs | none
    return ()
  | n+1,.sign false :: rest => do diagnostic id n (← piece id rest)
  | _,_ => none

def comparison (id : String) : Tokens → Option (Values.Text × Values.Text)
  | .word "if" :: .lp :: .text left :: .dot :: .word "charAt" :: .lp :: .word i :: .rp ::
    .equal true true :: .text right :: .dot :: .word "substring" :: .lp :: .word j ::
    .comma :: .word k :: .sign false :: .decimal 1 :: .rp :: .rp :: .lc ::
    .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: xs => do
    guard (id = i ∧ id = j ∧ id = k)
    diagnostic id xs.length xs
    return (left,right)
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((id,low,high),body) ← Parser.header (ts.map (·.kind))
  let (left,right) ← Parser.comparison id body
  let p : Program := ⟨left,right,low,high⟩
  guard (Valid p)
  return p

end JsProof.Test262.StringCharLoop
