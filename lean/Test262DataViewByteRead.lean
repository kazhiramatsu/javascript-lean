import Test262DataViewByteSyntax

/-! The parser consumes the entire Script. Numeric getter results and
undefined setter results can be assigned to local variables. Contract
checks may occur between arbitrary calls on multiple aliases. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.DataViewBytes
open DataViewRange (Arg Init Hook Expect)

namespace Parser
open TypedArrayBrands (Reader Tokens)
open DataViewRange.Parser (localId arg)

def atom : Reader Atom
  | .word "Symbol" :: .lp :: .rp :: xs
  | .word "Symbol" :: .lp :: .text _ :: .rp :: xs => some (.symbol,xs)
  | ts => do
    let (v,tail) ← arg ts
    return (.arg v,tail)

def boxed (ts : Tokens) : Option (Atom × Tokens) := do
  let .word "Object" :: .lp :: rest := ts | none
  let (v,.rp :: tail) ← atom rest | none
  return (v,tail)

def hook : Reader HookName
  | .word "valueOf" :: xs => some (.valueOf,xs)
  | .word "toString" :: xs => some (.toString,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: xs =>
    some (.toPrimitive,xs)
  | _ => none

def returning (ts : Tokens) : Option ((HookName × Atom) × Tokens) := do
  let .lc :: rest := ts | none
  let (method,xs) ← hook rest
  let xs := match xs with | .colon :: .word "function" :: tail => tail | _ => xs
  let .lp :: .rp :: .lc :: .word "return" :: rest := xs | none
  let (value,.semi :: .rc :: .rc :: tail) ← atom rest | none
  if let .arg (.name _) := value then none
  return ((method,value),tail)

def index : Reader Index
  | .lc :: .rc :: tail => some (.plain,tail)
  | .lb :: .rb :: tail => some (.array [],tail)
  | .lb :: .text s :: .rb :: tail => some (.array s,tail)
  | .lb :: .decimal n :: .rb :: tail => do
    guard (n ≤ 9)
    return (.array [48+n],tail)
  | ts => do
    if let some (a,tail) := boxed ts then return (.box a,tail)
    if let some ((key,value),tail) := returning ts then return (.returning key value,tail)
    let (v,tail) ← atom ts
    return (.atom v,tail)

def order : Reader Order
  | .lc :: .rc :: tail | .lb :: .rb :: tail => some (.object,tail)
  | ts => do
    if let some (a,tail) := boxed ts then return (.box a,tail)
    let (v,tail) ← atom ts
    return (.atom v,tail)

def call (ts : Tokens) : Option (Call × Tokens) := do
  let .word name :: .dot :: .word method :: .lp :: xs := ts | none
  guard (localId name)
  let op ← DataViewTable.lookup method
  let undef := Arg.literal (.constant .undef)
  let (offset,xs) ← match xs with
    | .rp :: _ => some (Index.atom (.arg undef),xs)
    | _ => index xs
  let (payload,xs) ← if op.write then
      match xs with
      | .rp :: _ => some (some undef,xs)
      | .comma :: rest => do
        let (v,tail) ← arg rest
        pure (some v,tail)
      | _ => none
    else some (none,xs)
  let (little,rest) ← match xs with
    | .rp :: tail => some (Order.atom (.arg undef),tail)
    | .comma :: rest => do
      let (endian,.rp :: tail) ← order rest | none
      pure (endian,tail)
    | _ => none
  return (⟨name,op,offset,payload,little⟩,rest)

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some (request,tail) := call ts then return (.apply request,tail)
  let .word name :: rest := ts | none
  guard (localId name)
  match rest with
  | .lb :: .decimal n :: .rb :: tail =>
    guard (n ≤ 4096)
    return (.byte name n,tail)
  | .dot :: .word key :: tail =>
    return (.metadata name (← DataViewTable.accessor (.named key)),tail)
  | _ => return (.name name,rest)

def body : Reader Source
  | .word "function" :: .lp :: .rp :: .lc :: rest => do
    let (p,.semi :: .rc :: tail) ← source rest | none
    return (p,tail)
  | .lp :: .rp :: .word "=>" :: rest => source rest
  | _ => none

def bind (name : String) (fresh : Bool) (ts : Tokens) : Option (Action × Tokens) := do
  guard (localId name)
  if let some (request,.semi :: rest) := call ts then
    return (.invoke request (some (name,fresh)),rest)
  if let some ((method,.arg (.literal ret)),.semi :: rest) := returning ts then
    guard fresh
    let key ← match method with
      | .valueOf => some Hook.valueOf
      | .toString => some Hook.toString
      | .toPrimitive => none
    return (.factory name key ret,rest)
  let (init,.semi :: tail) ← DataViewRange.Parser.init ts | none
  return (.bind name init fresh,tail)

-- A 21-digit integer ending in zero has at most 20 significant
-- decimal digits. Keep its exact integer for Number.ofNat, including
-- values on either side of a binary64 rounding boundary.
def expectedArg : Reader DataViewRange.Arg
  | .decimal n :: xs =>
    if 10^20 ≤ n ∧ n < 10^21 ∧ n%10 = 0 then
      some (.literal (.constant (.whole false n)),xs)
    else arg (.decimal n :: xs)
  | xs => arg xs

def action : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => do
    let (p,.comma :: tail) ← source rest | none
    let (value,xs) ← expectedArg tail
    return (.test p (.same value),← AccessorScripts.Parser.endAssertion xs)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma :: xs => do
    let expected ← match error with
      | "Test262Error" => some Expect.test262Error
      | "TypeError" => some Expect.typeError
      | "RangeError" => some Expect.rangeError
      | _ => none
    let (p,tail) ← body xs
    return (.test p expected,← AccessorScripts.Parser.endAssertion tail)
  | .word "var" :: .word name :: .semi :: xs => do
    guard (localId name)
    return (.bind name .empty true,xs)
  | .word "let" :: .word name :: .gt :: xs
  | .word "var" :: .word name :: .gt :: xs => bind name true xs
  | .word name :: .gt :: xs => bind name false xs
  | ts => do
    let (request,.semi :: tail) ← call ts | none
    return (.invoke request none,tail)

def actions : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (s,rest) ← action xs
    return s :: (← actions n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let kinds := ts.map Lex.Token.kind
  let p ← Parser.actions kinds.length kinds
  guard (p.any assertion)
  return p

end JsProof.Test262.DataViewBytes
