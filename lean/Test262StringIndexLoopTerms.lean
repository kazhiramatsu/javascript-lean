import Test262StringIndexLoopRun

/-! The window expression is one fromCharCode call or a parenthesized
left-associated sum. Offsets start at zero and increase exactly once.
The search offset and the expected result are read independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringIndexLoop.Parser
open TypedArrayBrands (Reader Tokens)
open Objects.Strings.Series (Origin)
open BigIntMethod.Parser (blockEnd)

structure Names where
  subject : String
  offset : String
  code : String

def term (code : String) (index : Nat) : Tokens → Option Tokens
  | .word "String" :: .dot :: .word "fromCharCode" :: .lp :: .word i :: .rp :: xs => do
    guard (i = code ∧ index = 0)
    return xs
  | .word "String" :: .dot :: .word "fromCharCode" :: .lp :: .word i ::
    .sign false :: .decimal n :: .rp :: xs => do
    guard (i = code ∧ index = n)
    return xs
  | _ => none

def more (code : String) (index : Nat) : Nat → Reader Nat
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let .sign false :: xs := ts | return (index,ts)
    more code (index+1) n (← term code index xs)

def query (code : String) : Reader Nat
  | .lp :: xs => do
    let tail ← term code 0 xs
    let (w,.rp :: rest) ← more code 1 (tail.length+1) tail | none
    return (w,rest)
  | xs => do return (1,← term code 0 xs)

def origin (offset : String) : Reader Origin
  | .decimal 0 :: tail => some (.zero,tail)
  | .word k :: .sign false :: .decimal 1 :: tail => do
    guard (k = offset)
    return (.next,tail)
  | .word k :: tail => do
    guard (k = offset)
    return (.current,tail)
  | _ => none

def call (ns : Names) : Reader (Nat × Origin)
  | .word obj :: .dot :: .word "indexOf" :: .lp :: xs => do
    guard (obj = ns.subject)
    let (width,.comma :: tail) ← query ns.code xs | none
    let (start,.rp :: rest) ← origin ns.offset tail | none
    return ((width,start),rest)
  | _ => none

def comparison (ns : Names) : Reader Bool
  | .word counter :: xs => do
    guard (counter = ns.offset)
    return (false,xs)
  | .sign true :: .decimal 1 :: xs => some (true,xs)
  | _ => none

def piece (ns : Names) : Tokens → Option Tokens
  | .text _ :: xs => some xs
  | .lp :: .word id :: .sign _ :: .decimal n :: .rp :: xs => do
    guard ((id = ns.offset ∨ id = ns.code) ∧ n ≤ 65536)
    return xs
  | .word id :: xs => do
    if id = ns.subject then return (← call ns (.word id :: xs)).2
    guard (id = ns.offset ∨ id = ns.code)
    return xs
  | _ => none

def diagnostic (ns : Names) : Nat → Tokens → Option Unit
  | _,.rp :: tail => do
    let [.rc] ← blockEnd tail | none
    return ()
  | n+1,.sign false :: xs => do diagnostic ns n (← piece ns xs)
  | _,_ => none

end JsProof.Test262.StringIndexLoop.Parser
