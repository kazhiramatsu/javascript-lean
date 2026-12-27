import Test262StringMethodRun
import Test262BigIntMethodRealmRead

/-! A capture is a Script var or const. The two intentional var
declarations named toString or valueOf may shadow the corresponding
inherited Object.prototype method in a fresh global environment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringMethod.Parser
open TypedArrayBrands (Reader Tokens)
open StringHome
open Values (Datum Text)
open BoxedMethod.Parser (literal)

structure Scope where
  foreign : Option String
  alias : String
  ref : Ref

def member : String → Option Member
  | "valueOf" => some .valueOf
  | "toString" => some .toString
  | _ => none

def path (foreign : Option String) : Tokens → Option Tokens
  | .word root :: .dot :: xs => do
    guard (foreign = some root)
    return xs
  | _ => none

def capture (foreign : Option String) : Reader Scope
  | .word kind :: .word alias :: .gt :: xs => do
    guard ((kind = "var" ∨ kind = "const") ∧ foreign ≠ some alias)
    let tail ← if foreign.isSome then path foreign xs else some xs
    let .word "String" :: .dot :: .word "prototype" :: .dot :: .word field :: .semi :: rest :=
      tail | none
    let m ← member field
    guard (Realm.scriptIdentifier alias || (kind == "var" && alias == m.name))
    return (⟨foreign,alias,⟨if foreign.isSome then .foreign else .current,m⟩⟩,rest)
  | _ => none

def setup (host : Bool) : Reader Scope := fun ts => do
  if host then
    let (name,rest) ← BigIntMethodRealm.global ts
    return ← capture (some name) rest
  capture none ts

def wrapped : Reader Text
  | .word "new" :: .word "String" :: .lp :: .rp :: rest => some ([],rest)
  | .word "new" :: .word "String" :: .lp :: .text s :: .rp :: rest
  | .word "Object" :: .lp :: .text s :: .rp :: rest => some (s,rest)
  | _ => none

def array : Nat → Reader (List Datum)
  | _,.rb :: rest => some ([],rest)
  | 0,_ => none
  | n+1,xs => do
    let (d,tail) ← literal xs
    match tail with
    | .rb :: rest => return ([d],rest)
    | .comma :: rest =>
      let (vs,ys) ← array n rest
      return (d :: vs,ys)
    | _ => none

def objectEnd : Tokens → Option Tokens
  | .comma :: .rc :: rest | .rc :: rest => some rest
  | _ => none

def argument : Reader Argument
  | .word "Symbol" :: .lp :: .rp :: rest => some (.symbol none,rest)
  | .word "Symbol" :: .lp :: .text s :: .rp :: rest => some (.symbol (some s),rest)
  | .lb :: xs => do
    let (vs,tail) ← array xs.length xs
    return (.array vs,tail)
  | .lc :: .word key :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "return" :: .text s :: xs => do
    let tail ← BigIntMethod.Parser.blockEnd xs
    return (.fake (← member key) s,← objectEnd tail)
  | xs => do
    if let some (s,tail) := wrapped xs then return (.boxed s,tail)
    let (d,tail) ← literal xs
    return (.primitive d,tail)

def operand (alias : String) (op : Operator) : Reader Operand
  | .lc :: .word key :: .colon :: .word value :: xs => do
    guard (key = op.first.name ∧ value = alias)
    return (.copied,← objectEnd xs)
  | xs => do
    let (s,tail) ← wrapped xs
    return (.real s,tail)

def use (alias : String) : Reader Use
  | .word name :: .dot :: .word "call" :: .lp :: xs => do
    guard (name = alias)
    if let .rp :: tail := xs then return (.apply (.primitive .undef),tail)
    let (arg,.rp :: tail) ← argument xs | none
    return (.apply arg,tail)
  | .text left :: .sign false :: xs => do
    let (right,rest) ← operand alias .add xs
    return (.op .add left right,rest)
  | .text left :: .dot :: .word "concat" :: .lp :: xs => do
    let (right,.rp :: rest) ← operand alias .concatenate xs | none
    return (.op .concatenate left right,rest)
  | .text s :: .dot :: .word field :: .lp :: .rp :: rest => do
    return (.direct (← member field) false s,rest)
  | xs => do
    let (s,.dot :: .word field :: .lp :: .rp :: rest) ← wrapped xs | none
    return (.direct (← member field) true s,rest)

end JsProof.Test262.StringMethod.Parser
