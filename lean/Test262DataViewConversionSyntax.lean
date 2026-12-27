import Test262DataViewConversionSetup

/-! Read the declarations and all observable operations in a byte
conversion Script. Method names come from the DataView operation
table. Callback parameters and both var scopes use disjoint names.
A diagnostic string may only append the current primitive input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.DataViewConversion
open Objects.DataViews
open TypedArrayBrands (Reader Tokens)
open ByteConversions (Field)

abbrev lexAll := DataViewScan.lexAll

namespace Parser

def names : List String → Bool
  | [] => true
  | x :: xs => DataViewRange.Parser.localId x && x != "byteConversionValues" &&
      !xs.contains x && names xs

structure Context where
  buffer : String
  view : String
  size : Nat
  alias : Option String
  values : String
  expected : Option (String × Field)
  input : String
  index : String

def Context.names (c : Context) : List String :=
  [c.buffer,c.view,c.values,c.input,c.index] ++ c.alias.toList ++
    (c.expected.map Prod.fst).toList

def Context.format (c : Context) : Format :=
  match c.expected with
  | none => .bigInt64
  | some (_,field) => field.format

def alias (buffer : String) : Reader (Option String)
  | .word "var" :: .word name :: .gt :: .word "new" :: xs => do
    let (.bytes (.named target) 0 none,.semi :: tail) ←
      DataViewRange.Parser.init (.word "new" :: xs) | none
    guard (target == buffer)
    return (some name,tail)
  | xs => some (none,xs)

def expected : Reader (Option (String × Field))
  | .word "var" :: .word name :: .gt :: .word "byteConversionValues" :: .dot ::
    .word "expected" :: .dot :: .word key :: .semi :: tail => do
    let field ← ByteConversions.fields.find? (fun f => f.name == key)
    guard (decide (field ≠ .clamped))
    return (some (name,field),tail)
  | xs => some (none,xs)

def declarations : Reader Context
  | .word "var" :: .word buffer :: .gt :: xs => do
    let (.buffer size,.semi :: .word "var" :: .word view :: .gt :: xs) ←
      DataViewRange.Parser.init xs | none
    let (.view (.named target) 0 none,.semi :: xs) ← DataViewRange.Parser.init xs | none
    guard (target == buffer)
    let (shared,.word "var" :: .word values :: .gt :: .word "byteConversionValues" ::
      .dot :: .word "values" :: .semi :: xs) ← alias buffer xs | none
    let (column,.word source :: .dot :: .word "forEach" :: .lp :: .word "function" ::
      .lp :: .word input :: .comma :: .word index :: .rp :: .lc :: tail) ← expected xs | none
    guard (values == source)
    let c : Context := ⟨buffer,view,size,shared,values,column,input,index⟩
    guard (names c.names)
    if shared.isSome then guard (decide (c.format = .uint8))
    return (c,tail)
  | _ => none

def endAssert (c : Context) : Tokens → Option Tokens
  | .rp :: .semi :: tail => some tail
  | .comma :: .text _ :: .sign false :: .word x :: .rp :: .semi :: tail =>
    if x == c.input then some tail else none
  | _ => none

def argument (c : Context) : Tokens → Option Tokens
  | .word "BigInt" :: .lp :: .word x :: .rp :: tail =>
    if c.expected.isNone && x == c.input then some tail else none
  | .word x :: tail => if c.expected.isSome && x == c.input then some tail else none
  | _ => none

def write (c : Context) : Tokens → Option Tokens
  | .word target :: .dot :: .word setter :: .lp :: .decimal 0 :: .comma :: xs => do
    guard (target == c.view && setter == DataViewTable.key ⟨true,c.format⟩)
    match ← argument c xs with
    | .comma :: .word "false" :: .rp :: tail | .rp :: tail => return tail
    | _ => none
  | _ => none

def read (c : Context) : Tokens → Option Tokens
  | .word target :: .dot :: .word getter :: .lp :: .decimal 0 :: .rp :: .comma :: tail =>
    if c.alias.isNone && target == c.view && getter == DataViewTable.key ⟨false,c.format⟩
    then some tail else none
  | .word target :: .lb :: .decimal 0 :: .rb :: .comma :: tail =>
    if c.alias == some target then some tail else none
  | _ => none

def observed (c : Context) (want : Option String) : Tokens → Option Tokens
  | .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let xs ← read c xs
    let xs ← match want,xs with
      | none,xs => argument c xs
      | some name,.word value :: xs => if name == value then some xs else none
      | _,_ => none
    endAssert c xs
  | _ => none

def returned (c : Context) (result : String) : Tokens → Option Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word value ::
    .comma :: .word expected :: xs => do
    guard (value == result && (expected == "undefined" || expected == "null"))
    let [.rc,.rp,.semi] ← endAssert c xs | none
    return expected == "undefined"
  | _ => none

end Parser
end JsProof.Test262.DataViewConversion
