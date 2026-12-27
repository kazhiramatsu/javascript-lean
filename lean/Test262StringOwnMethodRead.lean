import Test262StringOwnMethodRun

/-! Duplicate fields and borrowed methods with different source and
destination keys are rejected. Method bodies have no free references.
The catch body can only refer to its own lexical binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringOwnMethod
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open Objects
open StringCalls (Method)
open TypedArrayBrands (Tokens Reader)
open StringSplitOrder.Parser (member memberKey)

def value : Reader StringMember.Init := fun xs => do
  if let some (body,tail) := member xs then return (.action body,tail)
  let .colon :: tail := xs | none
  let (v,rest) ← BoxedMethod.Parser.literal tail
  return (.constant v,rest)

def properties (used : List Key) :
    Nat → Reader (List StringMember.Property × Method)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .word name :: .colon :: .word "String" :: .dot :: .word "prototype" ::
        .dot :: .word intrinsic :: .rc :: tail := ts then
      let m ← Method.resolve name
      guard (name == m.name && name == intrinsic && !used.contains m.key)
      return (([],m),tail)
    let (k,rest) ← memberKey ts
    guard (!used.contains k)
    let (init,.comma :: xs) ← value rest | none
    let ((ps,m),tail) ← properties (k :: used) n xs
    return ((⟨k,init⟩ :: ps,m),tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word name :: .gt :: .lc :: xs :=
    StringCalls.Parser.kinds false ts | none
  guard (Realm.scriptIdentifier name)
  let ((ps,m),.semi :: tail) ← Parser.properties [] 4 xs | none
  let (args,g) ← StringCaught.parse {values := [name]} name m.name tail
  return ⟨name,ps,m,args,g⟩

end JsProof.Test262.StringOwnMethod
