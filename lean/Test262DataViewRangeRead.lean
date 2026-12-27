import Test262DataViewScope

/-! Parse fixed-length ArrayBuffer, DataView and Uint8Array declarations,
conversion hooks and observations. Index and value operands cannot
evaluate user code until their conversion step. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.DataViewRange
open TypedArrayBrands

namespace Parser

def localId (s : String) : Bool :=
  bindingName s && s != "$DETACHBUFFER" && s != "$262"

def arg (ts : Tokens) : Option (Arg × Tokens) := do
  if let some (literal,xs) := SearchScripts.Parser.scalar ts then return (.literal literal,xs)
  let .word name :: rest := ts | none
  guard (localId name)
  return (.name name,rest)

def extent : Reader (Nat × Option Nat)
  | .rp :: tail => some ((0,none),tail)
  | .comma :: .decimal n :: .rp :: tail =>
    if n ≤ 4096 then some ((n,none),tail) else none
  | .comma :: .decimal n :: .comma :: .decimal m :: .rp :: tail =>
    if n ≤ 4096 ∧ m ≤ 4096 then some ((n,some m),tail) else none
  | _ => none

def makeView (typed : Bool) (xs : Tokens) : Option (Init × Tokens) := do
  let (base,xs) ← TypedArrayBrands.Parser.buffer xs
  if let .named name := base then guard (localId name)
  let ((offset,count),tail) ← extent xs
  return (if typed then .bytes base offset count else .view base offset count,tail)

def poisoned (name : String) (xs : Tokens) : Option (Init × Tokens) := do
  let method ← match name with
    | "valueOf" => some Hook.valueOf
    | "toString" => some Hook.toString
    | _ => none
  let xs := match xs with | .colon :: .word "function" :: rest => rest | _ => xs
  let .lp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: rest := xs | none
  let tail ← match rest with
    | .rp :: .semi :: .rc :: .rc :: tail
    | .text _ :: .rp :: .semi :: .rc :: .rc :: tail => some tail
    | _ => none
  return (.poisoned method,tail)

def init : Reader Init
  | .word "new" :: .word "ArrayBuffer" :: .lp :: xs => do
    let (size,tail) ← TypedArrayBrands.Parser.size xs
    return (.buffer size,tail)
  | .word "new" :: .word "DataView" :: .lp :: xs => makeView false xs
  | .word "new" :: .word "Uint8Array" :: .lp :: xs => makeView true xs
  | .word "Symbol" :: .lp :: .rp :: xs
  | .word "Symbol" :: .lp :: .text _ :: .rp :: xs => some (.symbol,xs)
  | .lc :: .word key :: xs => poisoned key xs
  | xs => do
    let (value,tail) ← arg xs
    return (.value value,tail)

def arguments (write : Bool) (xs : Tokens) : Option ((Arg × Option Arg × Bool) × Tokens) := do
  let undefined := Arg.literal (.constant .undef)
  let (index,xs) ← match xs with
    | .rp :: _ => some (undefined,xs)
    | _ => arg xs
  let (value,xs) ← if write then
      match xs with
      | .rp :: _ => some (some undefined,xs)
      | .comma :: rest => do
        let (v,tail) ← arg rest
        pure (some v,tail)
      | _ => none
    else some (none,xs)
  match xs with
  | .rp :: tail => return ((index,value,false),tail)
  | .comma :: .word "true" :: .rp :: tail => return ((index,value,true),tail)
  | .comma :: .word "false" :: .rp :: tail => return ((index,value,false),tail)
  | _ => none

def probe : Reader Probe
  | .word name :: .dot :: .word method :: .lp :: xs => do
    guard (localId name)
    let op ← DataViewTable.lookup method
    let ((index,value,little),tail) ← arguments op.write xs
    return (.call ⟨name,op,index,value,little⟩,tail)
  | .word name :: .dot :: .word key :: xs => do
    guard (localId name)
    return (.getter name (← DataViewTable.accessor (.named key)),xs)
  | .word name :: .lb :: .decimal n :: .rb :: xs => do
    guard (localId name && n ≤ 4096)
    return (.byte name n,xs)
  | _ => none

def body : Reader Probe
  | .word "function" :: .lp :: .rp :: .lc :: rest => do
    let (p,.semi :: .rc :: tail) ← probe rest | none
    return (p,tail)
  | .lp :: .rp :: .word "=>" :: rest => probe rest
  | _ => none

def detach : Reader BufferRef
  | .word name :: .rp :: .semi :: rest => do
    guard (localId name)
    return (.localId name,rest)
  | .word name :: .dot :: .word "buffer" :: .rp :: .semi :: rest => do
    guard (localId name)
    return (.fromView name,rest)
  | _ => none

def statement : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma :: xs => do
    let expected ← match error with
      | "Test262Error" => some Expect.test262Error
      | "TypeError" => some Expect.typeError
      | "RangeError" => some Expect.rangeError
      | _ => none
    let (p,tail) ← body xs
    return (.observe p expected,← AccessorScripts.Parser.endAssertion tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => do
    let (p,.comma :: tail) ← probe rest | none
    let (value,xs) ← arg tail
    return (.observe p (.same value),← AccessorScripts.Parser.endAssertion xs)
  | .word "$DETACHBUFFER" :: .lp :: xs => do
    let (target,tail) ← detach xs
    return (.detach target,tail)
  | .word "let" :: .word name :: .gt :: xs
  | .word "var" :: .word name :: .gt :: xs => do
    guard (localId name)
    let (initial,.semi :: tail) ← init xs | none
    return (.bind name initial,tail)
  | .word "var" :: .word name :: .semi :: xs => do
    guard (localId name)
    return (.bind name .empty,xs)
  | .word name :: .gt :: xs => do
    guard (localId name)
    let (next,.semi :: tail) ← init xs | none
    return (.assign name next,tail)
  | _ => none

def statements : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (s,rest) ← statement xs
    return s :: (← statements n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let parts := ts.map Lex.Token.kind
  let program ← Parser.statements parts.length parts
  guard (program.any observation)
  return program

end JsProof.Test262.DataViewRange
