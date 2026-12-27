import Test262StringHintRun

/-! Recognize conversion fields together with ordinary toNumber.
The latter name has no special ToPrimitive meaning. An ASI site
after a declaration's literal requires a real line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringHint.Parser
open Objects
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open StringSplitOrder (Body Entries)

def inserted : Lex.Tokens → Tokens
  | [] => []
  | ⟨.rc,_,_⟩ :: rest =>
    match rest with
    | ⟨.word "String",_,true⟩ :: _ | ⟨.word "if",_,true⟩ :: _ => .rc :: .semi :: inserted rest
    | _ => .rc :: inserted rest
  | t :: rest => t.kind :: inserted rest

theorem line_check : inserted [⟨.rc,0,false⟩,⟨.word "if",1,false⟩] = [.rc,.word "if"] ∧
    inserted [⟨.rc,0,false⟩,⟨.word "if",2,true⟩] = [.rc,.semi,.word "if"] := ⟨rfl,rfl⟩

def legal (n : String) :=
  Realm.scriptIdentifier n && !["assert","arguments","eval","undefined"].contains n

def primitive : Reader Datum
  | .word "void" :: .decimal 0 :: xs => some (.undef,xs)
  | .word "Number" :: .dot :: .word "NaN" :: xs => some (.number .nan,xs)
  | xs => StringCreation.Parser.datum xs

def result : Reader Body
  | .word "return" :: .word "new" :: .word "Object" :: .lp :: .rp :: tail
  | .word "return" :: .lc :: .rc :: tail => do
    return (.fresh,← blockEnd tail)
  | .word "return" :: xs => do
    let (d,tail) ← primitive xs
    return (.give d,← blockEnd tail)
  | .word "throw" :: .text s :: tail => do
    return (.throwText s,← blockEnd tail)
  | _ => none

def method : Reader Body
  | .word "function" :: .lp :: .rp :: .lc :: xs => result xs
  | _ => none

def methodKey (name : String) : Option Key := do
  guard (name = "toString" ∨ name = "valueOf" ∨ name = "toNumber")
  return PrimitiveHome.key name

def entries (used : List String) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: tail := ts then return ([],tail)
    let .word name :: .colon :: xs := ts | none
    guard (!used.contains name)
    let k ← methodKey name
    let (body,tail) ← method xs
    match tail with
    | .rc :: rest => return ([(k,body)],rest)
    | .comma :: rest =>
      let (ds,tail) ← entries (name :: used) n rest
      return ((k,body) :: ds,tail)
    | _ => none

def declaration : Reader (String × Action)
  | .word "var" :: .word name :: .gt :: .lc :: xs => do
    guard (legal name)
    let (fields,.semi :: rest) ← entries [] (xs.length+1) xs | none
    return ((name,.declare name fields),rest)
  | _ => none

def param : Reader (Option Datum)
  | .rp :: xs => some (none,xs)
  | xs => do
    let (d,.rp :: tail) ← primitive xs | none
    return (some d,tail)

def argument (names : List String) : Reader Argument
  | .word "new" :: .word "Number" :: .lp :: xs => do
    let (d,tail) ← param xs
    if let some (.big _) := d then none else return (.numeric d,tail)
  | .word "new" :: .word "Boolean" :: .lp :: xs => do
    let (d,tail) ← param xs
    return (.boolean d,tail)
  | .word "new" :: .word "Array" :: .lp :: xs => do
    let (ds,tail) ← StringCreation.Parser.items false xs.length xs
    return (.array ds,tail)
  | ts => do
    if let .word name :: tail := ts then
      if names.contains name then return (.binding name,tail)
    let (d,tail) ← primitive ts
    return (.literal d,tail)

end JsProof.Test262.StringHint.Parser
