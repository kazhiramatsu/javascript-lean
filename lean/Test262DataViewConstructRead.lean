import Test262DataViewConstructState

/-! Read pristine fixed/variable buffer declarations, prototype assignments
and own accessors on a freshly bound ordinary function. Lookup of a
local name is checked at each use. Catch parameters are local to the
handler and may legitimately shadow a later unrelated variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewConstruct
open TypedArrayBrands

abbrev lexAll := DataViewScan.lexAll

namespace Parser
open DataViewResize.Parser

structure Setup where
  name : String
  kind : Buffer
  size : Nat

structure Environment where
  setup : Setup
  fn : String
  action : Target
  expected : Option String := none
  literal : Option String := none
  flag : Option String := none
  offset : Option (String × Nat) := none

def Environment.names (e : Environment) : List String :=
  [e.setup.name,e.fn] ++ e.expected.toList ++ e.literal.toList ++ e.flag.toList ++
    (e.offset.map Prod.fst).toList

def fixed (keyword : String) : Reader Setup
  | .word k :: .word name :: .gt :: .word "new" :: .word ctor ::
    .lp :: .decimal size :: .rp :: .semi :: rest => do
    guard (k = keyword ∧ size ≤ 4096)
    let kind ← match ctor with
      | "ArrayBuffer" => some Buffer.regular
      | "SharedArrayBuffer" => some Buffer.shared
      | _ => none
    return (⟨name,kind,size⟩,rest)
  | _ => none

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  if let some (tag,xs) := header ts then
    let ((name,size,limit),xs) ← DataViewResize.Parser.buffer xs
    return (⟨name,.resizable limit tag,size⟩,xs)
  fixed "var" ts

def undefinedVar : Reader (Option String)
  | .word "var" :: .word name :: .semi :: rest => some (some name,rest)
  | xs => some (none,xs)

def objVar : Reader (Option String)
  | .word "var" :: .word name :: .gt :: .lc :: .rc :: .semi :: rest => some (some name,rest)
  | xs => some (none,xs)

def ordinary (b : Setup) : Reader Environment
  | .word "function" :: .word name :: .lp :: .rp :: .lc :: .rc :: xs => do
    let (obj,.word fn :: .dot :: .word "prototype" :: .gt :: .word v :: .semi :: xs) ←
      objVar xs | none
    guard (name = fn)
    guard (v = "null" ∨ obj = some v)
    return ({setup := b, fn, action := .write (v != "null"), literal := obj},xs)
  | _ => none

def testError : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: xs
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: .rp ::
    .semi :: xs => some xs
  | _ => none

def answer : Reader Answer
  | .word "RangeError" :: xs => some (.range,xs)
  | .word "TypeError" :: xs => some (.type,xs)
  | .word "Test262Error" :: xs => some (.test,xs)
  | .word "null" :: xs => some (.null,xs)
  | .decimal n :: xs => if n ≤ 4096 then some (.size n,xs) else none
  | _ => none

def expectedWrite : Option String → Reader (Option Answer)
  | none,xs => some (none,xs)
  | some name,.word target :: .gt :: xs => do
    guard (target = name)
    let (v,.semi :: xs) ← answer xs | none
    return (some v,xs)
  | _,_ => none

def resizeAction (base : String) (dest : Option String) (ts : Tokens) :
    Option (Action × Tokens) := do
  let (n,xs) ← requested base ts
  let (yes,xs) ← expectedWrite dest xs
  let xs ← handler dest.toList xs
  let (no,.rc :: xs) ← expectedWrite dest xs | none
  return (.resize n yes no,xs)

def body (base : String) (dest : Option String) : Reader Action
  | .word "$DETACHBUFFER" :: .lp :: .word b :: .rp :: .semi ::
    .word "return" :: .word "DataView" :: .dot :: .word "prototype" :: .semi :: rest => do
    guard (base = b ∧ dest = none)
    return (.detach,rest)
  | ts => do
    if let some xs := testError ts then
      guard (dest = none)
      return (.raise,xs)
    resizeAction base dest ts

def getterHead : Tokens → Option Tokens
  | .word "get" :: .lp :: .rp :: .lc :: xs
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => some xs
  | _ => none

def descriptor (b : String) (dest : Option String) : Reader Action
  | .comma :: .text key :: .comma :: .lc :: xs => do
    guard (key = Assignments.ascii "prototype")
    let (a,.rc :: .rc :: .rp :: .semi :: xs) ← body b dest (← getterHead xs) | none
    return (a,xs)
  | _ => none

def bind : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .dot :: .word "bind" :: .lp ::
    .word "null" :: .rp :: xs
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .dot :: .word "bind" :: .lp ::
    .rp :: xs => some xs
  | _ => none

def accessor (b : Setup) (dest : Option String) : Reader Environment
  | .word "var" :: .word name :: .gt :: xs => do
    let .semi :: .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
      .word fn :: xs ← bind xs | none
    guard (name = fn)
    let (act,xs) ← descriptor b.name dest xs
    return ({setup := b, fn, action := .getter act, expected := dest},xs)
  | _ => none

def early : Reader Environment
  | .word "let" :: .word fn :: .gt :: .word "Object" :: .dot :: .word "defineProperty" ::
    .lp :: xs => do
    let (.raise,xs) ← descriptor "" none (← bind xs) | none
    let (b,.word "let" :: .word off :: .gt :: .decimal n :: .semi :: xs) ← fixed "let" xs | none
    guard (n ≤ 4096)
    return ({setup := b, fn, action := .getter .raise, offset := some (off,n)},xs)
  | _ => none

def effectful (b : Setup) : Reader Environment
  | .word "var" :: .word flag :: .gt :: .word "false" :: .semi ::
    .word "var" :: .word name :: .gt :: .lc :: .word "valueOf" :: .lp :: .rp :: .lc ::
    .word outer :: .gt :: .word "true" :: .semi :: .word "return" :: .decimal n :: .semi ::
    .rc :: .rc :: .semi :: xs => do
    guard (flag = outer ∧ n ≤ 4096)
    let (e,xs) ← accessor b none xs
    return ({e with flag := some flag, offset := some (name,n)},xs)
  | _ => none

def environment (ts : Tokens) : Option (Environment × Tokens) := do
  if let some found := early ts then return found
  let (b,xs) ← setup ts
  if let some found := ordinary b xs then return found
  if let some found := effectful b xs then return found
  let (dest,xs) ← undefinedVar xs
  accessor b dest xs

end Parser
end JsProof.Test262.DataViewConstruct
