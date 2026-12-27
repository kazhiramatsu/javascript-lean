import Test262StringGateRun

/-! A single attempt and its complete TypeError handler. Distinguish
the constructor expression after a second new from an ordinary
String call. A lone new String() never means new (String()). -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringGate
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (blockEnd)

def built : Reader Origin
  | .word "new" :: .word "String" :: .lp :: .rp :: tail => some (.string true none,tail)
  | .word "new" :: .word "String" :: .lp :: .text s :: .rp :: tail =>
    some (.string true (some s),tail)
  | .word "new" :: .word "String" :: tail => some (.string true none,tail)
  | .word "new" :: .word "Object" :: .lp :: .text s :: .rp :: tail => some (.object s,tail)
  | _ => none

def origin : Reader Origin
  | .word "String" :: .lp :: .rp :: tail => some (.string false none,tail)
  | .word "String" :: .lp :: .text s :: .rp :: tail => some (.string false (some s),tail)
  | .word "String" :: tail => some (.intrinsic,tail)
  | ts => built ts

def binding : Reader (Option (String × Origin))
  | .word "var" :: .word n :: .gt :: xs => do
    guard (Realm.scriptIdentifier n && !["eval","arguments","undefined"].contains n)
    let (x,.semi :: tail) ← origin xs | none
    return (some (n,x),tail)
  | ts => some (none,ts)

def named (n : String) (x : Origin) : Reader Program
  | .word id :: .lp :: .rp :: .semi :: tail => do
    guard (id = n)
    return (⟨x,.call⟩,tail)
  | .word "new" :: .word id :: .semi :: tail
  | .word "new" :: .word id :: .lp :: .rp :: .semi :: tail => do
    guard (id = n)
    return (⟨x,.construct⟩,tail)
  | _ => none

def immediate : Reader Program
  | .word "new" :: .word "new" :: xs => do
    let (v,tail) ← built (.word "new" :: xs)
    match tail with
    | .semi :: rest | .lp :: .rp :: .semi :: rest => return (⟨v,.construct⟩,rest)
    | _ => none
  | ts => do
    let (v,.lp :: .rp :: .semi :: tail) ← origin ts | none
    return (⟨v,.call⟩,tail)

def diagnostic (err : String) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .text _ :: .rp :: xs => blockEnd xs
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .text _ :: .sign false :: .word name :: .rp :: xs => do
    guard (name = err)
    blockEnd xs
  | _ => none

def program (ts : Tokens) : Option Program := do
  let (setup,.word "try" :: .lc :: xs) ← binding ts | none
  let (call,ts) ← match setup with
    | none => immediate xs
    | some (name,v) => named name v xs
  let .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: .rp :: tail := ts | none
  let .word "catch" :: .lp :: .word e :: .rp :: .lc :: .word "if" :: .lp ::
    .bang :: .lp :: .word test :: .word "instanceof" :: .word "TypeError" ::
    .rp :: .rp :: .lc :: xs ← blockEnd tail | none
  guard (Realm.scriptIdentifier e ∧ e = test ∧ setup.map Prod.fst ≠ some e)
  let [.rc] ← diagnostic e xs | none
  return call

end Parser
def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)
end JsProof.Test262.StringGate
