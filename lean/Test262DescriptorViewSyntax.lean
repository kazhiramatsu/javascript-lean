import Test262DescriptorViewConstruction

/-! A projected primary is a reference to a fixed intrinsic or a
fresh allocation. Its constructor may receive only primitive inputs
known to terminate without user code. Function bodies and ordinary
literal fields use the shared parser. Unsupported calls do not become
references to projected objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DescriptorView
open DescriptorScripts (Statement localName)
open DescriptorScripts.Parser (Tokens Reader)
open Values (Text)
abbrev Term := DescriptorScripts.Expr

def family (name : String) : Option Family :=
  families.find? (fun f => decide (f.name = name))

theorem named (f : Family) : family f.name = some f := by cases f <;> rfl

def intrinsic : String → Option String
  | "Math" => some "#Math"
  | "JSON" => some "#JSON"
  | "this" => some "#this"
  | _ => none

def ordinaryCharacter (c : Nat) :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 32

def simpleArg (f : Family) : DescriptorScripts.Scalar → Bool
  | .constant (.text s) =>
    match f with
    | .regexp => s.all ordinaryCharacter
    | .string | .error | .evalError | .rangeError | .referenceError | .syntaxError
    | .typeError | .uriError => true
    | _ => false
  | .constant (.whole sign n) =>
    match f with
    | .array => !sign && n ≤ 4294967295
    | .number | .date => true
    | _ => false
  | .constant (.flag _) => f == .boolean
  | .decimal .. => f == .number
  | _ => false

def instanceOf (f : Family) : Reader Term
  | .rp :: more => some (.instance f.owner,more)
  | xs => do
    let (x,.rp :: more) ← SearchScripts.Parser.scalar xs | none
    guard (simpleArg f x)
    return (.instance f.owner,more)

def extension : Reader Term
  | .word "new" :: .word ctor :: .lp :: ts => do instanceOf (← family ctor) ts
  | .word n :: .dot :: .word "prototype" :: ts => do
    let f ← family n
    return (.name f.target,ts)
  | .word n :: ts => do return (.name (← intrinsic n),ts)
  | .lb :: .rb :: ts => some (.instance Family.array.owner,ts)
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "return" ::
    .word "arguments" :: .semi :: .rc :: .rp :: .lp :: .rp :: ts => some (.actuals [],ts)
  | _ => none

def value : Nat → Reader Term
  | 0,_ => none
  | fuel+1,ts => do
    let (base,tail) ← extension ts <|> DescriptorScripts.Parser.primary (value fuel) ts
    if let some (k,more) := DescriptorScripts.Parser.access (value fuel) tail then
      return (.member base k,more)
    return (base,tail)

def extra : Reader Statement
  | .word "var" :: .word id :: .gt :: ts => do
    guard (localName id)
    let (v,.semi :: tail) ← value 16 ts | none
    return (.declare id (some v),tail)
  | ts => do
    let (v,tail) ← value 16 ts
    match v,tail with
    | .member b k,.gt :: rhs => do
      let (x,.semi :: rest) ← value 16 rhs | none
      return (.act (.write b k x),rest)
    | .apply op b k x,.semi :: rest =>
      return (.act (.evaluate (.apply op b k x)),rest)
    | _,_ => none

def statement (ts : Tokens) := extra ts <|> DescriptorScripts.Parser.statement ts

def sequence : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← statement ts
    return x :: (← sequence n rest)

end JsProof.Test262.DescriptorView
