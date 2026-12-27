import Test262StringEditionRun

/-! The built-in family, the well-known symbol and the actual
primitive come from independent source expressions. Match array
assertions consume every observed index, input and element in order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringEdition.Parser
open Objects.Strings.Protocol (Method)
open TypedArrayBrands (Reader Tokens)
open Values (Datum Text Number)
open BoxedMethod.Parser (literal)

def target : String → Option Family
  | "Boolean" => some .boolean
  | "Number" => some .number
  | "String" => some .string
  | "BigInt" => some .big
  | _ => none

def setup : Reader Setup
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word family :: .dot ::
    .word "prototype" :: .comma :: .word "Symbol" :: .dot :: .word selector :: .comma ::
    .lc :: .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text msg :: .rp ::
    .semi :: .rc :: .comma :: .rc :: .rp :: .semi :: rest => do
      return (⟨← target family,← Symbols.lookup selector,msg⟩,rest)
  | _ => none

def bind : Reader (String × Datum)
  | .word "var" :: .word name :: .gt :: ts => do
    guard (Realm.scriptIdentifier name)
    let (v,.semi :: rest) ← literal ts | none
    return ((name,v),rest)
  | _ => none

def available (name : String) (used : List String) :=
  Realm.scriptIdentifier name && !used.contains name

def items : Reader (List Text)
  | .rb :: tail => some ([],tail)
  | .text s :: .rb :: tail => some ([s],tail)
  | .text s :: .comma :: rest => do
    let (ss,tail) ← items rest
    return (s :: ss,tail)
  | _ => none

def array (name : String) (index : Option Nat) : Reader Unit
  | .word varName :: xs => do
    guard (varName = name)
    match index with
    | none => return ((),xs)
    | some i =>
      let .lb :: .decimal n :: .rb :: tail := xs | none
      guard (i = n ∧ n < 4294967295)
      return ((),tail)
  | _ => none

def entry (name : String) (idx : Option Nat) : Reader Hit
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((),.dot :: .word "index" :: .comma :: .decimal i :: .rp :: .semi ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: second) ← array name idx xs | none
    guard (i ≤ 9007199254740991)
    let ((),.dot :: .word "input" :: .comma :: .text input :: .rp :: .semi ::
      .word "assert" :: .dot :: .word "compareArray" :: .lp :: third) ← array name idx second | none
    let ((),.comma :: .lb :: fields) ← array name idx third | none
    let (elements,.rp :: .semi :: tail) ← items fields | none
    return (⟨i,input,elements⟩,tail)
  | _ => none

def entries (name : String) (idx : Nat) : Nat → Tokens → Option (List Hit × Nat)
  | 0,_ => none
  | n+1,ts => do
    if let [.word "assert",.dot,.word "sameValue",.lp,.word name',.dot,.word "length",
        .comma,.decimal count,.rp,.semi] := ts then
      guard (name = name' ∧ count ≤ 4294967295)
      return ([],count)
    let (x,tail) ← entry name (some idx) ts
    let (xs,count) ← entries name (idx+1) n tail
    return (x :: xs,count)

def split (localName : String) (v : Datum) : Reader Test
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .text subject :: .dot ::
    .word "split" :: .lp :: .word name :: tail => do
      guard (name = localName)
      let (extra,rest) ← match tail with
        | .rp :: rest => some (Datum.undef,rest)
        | .comma :: .decimal n :: .rp :: rest =>
          if n < 4294967296 then some (Datum.number (Number.ofNat n),rest) else none
        | _ => none
      let .comma :: .lb :: fields := rest | none
      let (xs,.rp :: .semi :: last) ← items fields | none
      return (⟨⟨.split,subject,v,extra⟩,.pieces xs⟩,last)
  | _ => none

end JsProof.Test262.StringEdition.Parser
