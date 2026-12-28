import Test262ReflectAbruptRun

/-! All method selection comes from the script. The file path,
asserted error and front matter cannot select the operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectAbrupt
open DescriptorScripts.Parser (Tokens Reader)
open Objects.Reflection (Method)
open Values (Datum)

abbrev lexAll := SearchScripts.lexAll

def localName (x : String) :=
  DescriptorScripts.localName x && x != "arguments" && x != "eval"

def intact : Lex.Tokens → Bool
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _::ts => intact ts
  | [] => true

def method : String → Option Method
  | "defineProperty" => some .define
  | "deleteProperty" => some .erase
  | "get" => some .read
  | "getOwnPropertyDescriptor" => some .own
  | "getPrototypeOf" => some .prototype
  | "has" => some .has
  | "isExtensible" => some .extensible
  | "preventExtensions" => some .prevent
  | "set" => some .write
  | _ => none

theorem spelling (m : Method) : method m.spelling = some m := by cases m <;> rfl

def literal : Reader Datum
  | .text s :: ts => some (.text s,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | .word "null" :: ts => some (.null,ts)
  | .word "true" :: ts => some (.flag true,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .decimal n :: ts => do
    guard (n < 10^20)
    return (.number (.ofNat n),ts)
  | .bigint n :: ts => some (.big n,ts)
  | _ => none

def operand : Reader Argument
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol,ts)
  | .word "Symbol" :: .lp :: ts => do
    let (_,.rp :: rest) ← literal ts | none
    return (.symbol,rest)
  | .lc :: .rc :: ts => some (.empty,ts)
  | ts => do
    if let some (d,rest) := literal ts then return (.literal d,rest)
    let .word x :: tail := ts | none
    guard (localName x)
    return (.name x,tail)

def operands : Nat → Reader (List Argument)
  | 0,_ => none
  | n+1,ts => do
    let (arg,rest) ← operand ts
    match rest with
    | .rp :: tail => return ([arg],tail)
    | .comma :: tail => do
      let (args,final) ← operands n tail
      return (arg :: args,final)
    | _ => none

def throwing : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: .word "throw" ::
    .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: .rc :: ts => some ts
  | _ => none

def initializer : Reader Seed
  | .lc :: .rc :: .semi :: ts => some (.empty,ts)
  | .lc :: .word "toString" :: .colon :: ts => do
    let .rc :: .semi :: rest ← throwing ts | none
    return (.raisingKey,rest)
  | .word "Object" :: .dot :: .word "create" :: .lp :: .word x :: .rp :: .semi :: ts => do
    guard (localName x)
    return (.inheritFrom x,ts)
  | .word "new" :: .word "Proxy" :: .lp :: .word x :: .comma ::
    .lc :: .word trap :: .colon :: ts => do
    guard (localName x)
    let .rc :: .rp :: .semi :: rest ← throwing ts | none
    return (.proxy x (← method trap),rest)
  | _ => none

end JsProof.Test262.ReflectAbrupt
