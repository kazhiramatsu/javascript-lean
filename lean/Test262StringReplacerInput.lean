import Test262StringReplacerRun

/-! Parse the function without resolving its free variables too early.
Record all three expected references. They will be looked up after
the remaining var initializers and before the sole call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringReplacer.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Datum Text)
open BigIntMethod.Parser (blockEnd close)
open StringHook.Parser (tick)
open StringFlags.Parser (closeDescriptor)
open StringPoison.Parser (count)

structure Raw where
  first : String
  second : String
  expectedThis : String
  expectedFirst : String
  expectedSecond : String
  length : Nat
  result : Datum

structure Header where
  count : String
  pattern : String
  rx : StringFlags.Literal
  fn : Raw
  reason : Text

def literal : Reader Datum
  | .text s :: xs => do
    guard (Objects.Strings.allowed s)
    return (.text s,xs)
  | .decimal n :: xs => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | _ => none

def equal (param : String) : Reader String
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual :: .comma ::
      .word expected :: xs => do
    guard (actual = param)
    return (expected,← close none xs)
  | _ => none

def length : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "arguments" :: .dot ::
      .word "length" :: .comma :: .decimal n :: xs => do
    guard (n ≤ 9007199254740991)
    return (n,← close none xs)
  | _ => none

def function (counter : String) : Reader Raw
  | .word "function" :: .lp :: .word a :: .comma :: .word b :: .rp :: .lc :: xs => do
    let (x,rest) ← equal "this" xs
    let (y,more) ← equal a rest
    let (z,tail) ← equal b more
    let (n,next) ← length tail
    let .word "return" :: ret ← tick counter next | none
    let (d,last) ← literal ret
    return (⟨a,b,x,y,z,n,d⟩,← blockEnd last)
  | _ => none

def property (name : String) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word id :: .comma ::
      xs => if name = id then some xs else none
  | _ => none

def symbol (obj counter : String) : Reader Raw := fun ts => do
  let .word "Symbol" :: .dot :: .word "replace" :: .comma :: .lc :: .word "value" ::
    .colon :: more ← property obj ts | none
  let (fn,tail) ← function counter more
  return (fn,← closeDescriptor tail)

def poison (obj : String) : Reader Text := fun ts => do
  let .text key :: .comma :: .lc :: .word "value" :: .colon :: .word "function" ::
    .lp :: .rp :: .lc :: .word "throw" :: .text reason :: more ← property obj ts | none
  guard (key = Assignments.ascii "toString")
  return (reason,← closeDescriptor (← blockEnd more))

def counter : Reader String
  | .word "var" :: .word name :: .gt :: .decimal 0 :: .semi :: xs => some (name,xs)
  | _ => none

def header (ts : Tokens) : Option (Header × Tokens) := do
  let (calls,.word "var" :: .word obj :: .gt :: rest) ← counter ts | none
  let (rx,.semi :: xs) ← StringFlags.Parser.token rest | none
  let (fn,more) ← symbol obj calls xs
  let (reason,tail) ← poison obj more
  return (⟨calls,obj,rx,fn,reason⟩,tail)

end JsProof.Test262.StringReplacer.Parser
