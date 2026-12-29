import Test262AccessorSurfaceTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.AccessorSurface
open TypedArrayBrands (Tokens)
open SymbolDescriptor.Parser (readFields)

def inspected (s : Slot) (x : String) (ts : Tokens) : Option Program := do
  let (left,more) ← before x ts
  let (right,rest) ← before x more
  let (write,e,c) ← attributes s rest
  match left,right with
  | (.getterType,kind),(.setter,noneExpected)
  | (.setter,noneExpected),(.getterType,kind) =>
    return .inspect s write noneExpected kind e c
  | _,_ => none

def descriptor (s : Slot) (x : String) : Tokens → Option Program
  | .dot :: .word "get" :: .semi :: .word "verifyProperty" :: .lp :: .word y :: ts
  | .semi :: .word "verifyProperty" :: .lp :: .word y :: .dot :: .word "get" :: ts => do
    guard (x == y)
    metadataFor s ts
  | .semi :: ts => inspected s x ts
  | _ => none

def direct (ts : Tokens) : Option Program := do
  if let some (s,rest) := methodAt ts then return ← metadataFor s rest
  let (s,.comma :: .lc :: xs) ← address ts | none
  guard (s = .toPrimitive)
  let d ← readFields 4 {} xs
  guard d.value.isNone
  return .direct s (← d.writable) (← d.enumerable) (← d.configurable)

def decode : Tokens → Option Program
  | .word "var" :: .word x :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: ts => do
    guard (Realm.scriptIdentifier x)
    let (s,.rp :: rest) ← address ts | none
    guard s.getter
    descriptor s x rest
  | .word "verifyProperty" :: .lp :: ts => direct ts
  | _ => none

def parse (ts : Lex.Tokens) := decode (ts.map Lex.Token.kind)

end JsProof.Test262.AccessorSurface
