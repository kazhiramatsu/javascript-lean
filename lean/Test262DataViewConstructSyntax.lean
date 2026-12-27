import Test262DataViewConstructRead

/-! Reflect.construct always receives a dense array of already
evaluated arguments. The callback may run in assert.throws, a
try/catch statement, or a direct initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewConstruct
open TypedArrayBrands

namespace Parser

def operands (e : Environment) (xs : Tokens) : Option ((Nat × Option Nat) × Tokens) := do
  if let some (name,n) := e.offset then
    let .comma :: .word off :: rest := xs | none
    guard (off = name)
    return ((n,none),rest)
  DataViewResize.Parser.region xs

def call (e : Environment) : Reader (Nat × Option Nat)
  | .word "Reflect" :: .dot :: .word "construct" :: .lp :: .word "DataView" :: .comma ::
    .lb :: .word base :: rest => do
    guard (base = e.setup.name)
    let (args,.rb :: .comma :: .word fn :: .rp :: .semi :: xs) ← operands e rest | none
    guard (fn = e.fn)
    return (args,xs)
  | _ => none

def build (e : Environment) (a : Nat × Option Nat) (expect : Expect)
    (flag : Option Bool := none) : Program :=
  ⟨e.setup.kind,e.setup.size,e.action,a.1,e.flag.isSome,a.2,expect,flag⟩

def asserted : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => some xs
  | _ => none

def boolean : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

def finalFlag (e : Environment) (xs : Tokens) : Option (Option Bool) := do
  if let some expected := e.flag then
    let .word flag :: .comma :: xs ← asserted xs | none
    guard (flag = expected)
    let (v,xs) ← boolean xs
    let [] ← AccessorScripts.Parser.endAssertion xs | none
    return some v
  guard xs.isEmpty
  return none

def closure : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .word "=>" :: .lc :: xs => some xs
  | _ => none

def abrupt (e : Environment) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (error,.comma :: xs) ← answer xs | none
    match error with
    | .test | .range | .type => pure ()
    | _ => none
    let (a,.rc :: xs) ← call e (← closure xs) | none
    return build e a (.thrown error) (← finalFlag e (← AccessorScripts.Parser.endAssertion xs))
  | _ => none

def caught (e : Environment) : Tokens → Option Program
  | .word "var" :: .word got :: .gt :: .word "null" :: .semi :: .word "try" :: .lc :: xs => do
    guard (DataViewResize.Parser.distinct (got :: e.names))
    let (a,.rc :: .word "catch" :: .lp :: .word localName :: .rp :: .lc ::
      .word dest :: .gt :: .word err :: .dot :: .word "constructor" :: .semi :: .rc :: xs) ←
      call e xs | none
    guard (DataViewRange.Parser.localId localName)
    guard (localName ≠ got ∧ localName = err ∧ dest = got)
    let .word actual :: .comma :: .word expected :: xs ← asserted xs | none
    guard (actual = got ∧ e.expected = some expected)
    let [] ← AccessorScripts.Parser.endAssertion xs | none
    return build e a .captured
  | _ => none

def intrinsic : Reader Bool
  | .word "DataView" :: rest => some (false,rest)
  | .word "Object" :: rest => some (true,rest)
  | _ => none

def prototype (e : Environment) : Reader Bool
  | .word "DataView" :: .dot :: .word "prototype" :: xs => some (false,xs)
  | .word v :: xs => if e.literal = some v then some (true,xs) else none
  | _ => none

def length (e : Environment) : Reader (Option Nat)
  | .decimal n :: xs => if n ≤ 4096 then some (some n,xs) else none
  | .word v :: xs => if e.expected = some v then some (none,xs) else none
  | _ => none

def observation (e : Environment) (name : String) (ctor : Bool) : Reader Expect
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word sample :: .rp ::
    .comma :: rest => do
    guard (sample = name)
    let (value,xs) ← prototype e rest
    return (.prototype ctor value,xs)
  | .word sample :: .dot :: .word "byteLength" :: .comma :: rest => do
    guard (sample = name)
    let (value,xs) ← length e rest
    return (.length ctor value,xs)
  | _ => none

def normal (e : Environment) : Tokens → Option Program
  | .word "var" :: .word sample :: .gt :: xs => do
    guard (DataViewResize.Parser.distinct (sample :: e.names))
    let (a,xs) ← call e xs
    let .word result :: .dot :: .word "constructor" :: .comma :: xs ← asserted xs | none
    guard (result = sample)
    let (ctor,xs) ← intrinsic xs
    let xs ← AccessorScripts.Parser.endAssertion xs
    let (obs,xs) ← observation e sample ctor (← asserted xs)
    let [] ← AccessorScripts.Parser.endAssertion xs | none
    return build e a obs
  | _ => none

def program (ts : Tokens) : Option Program := do
  let (e,xs) ← environment ts
  guard (DataViewResize.Parser.distinct e.names)
  if let some p := abrupt e xs then return p
  guard e.flag.isNone
  if let some p := caught e xs then return p
  normal e xs

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.DataViewConstruct
