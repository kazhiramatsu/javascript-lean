import Test262JoinSyntax

/-! Complete statement consumption, including the fail-only diagnostic
branch of each strict comparison. An explicit else block must also
execute on every certified path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.JoinScripts
namespace Parser

private def diagnostic : Reader Expr
  | .lp :: xs => do
    let (value,.rp :: tail) ← expr xs | none
    return (value,tail)
  | xs => expr xs

private def legacy (xs : Tokens) : Option (Statement × Tokens) := do
  let (a,.equal true true :: rest) ← expr xs | none
  let (b,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: more) ← expr rest | none
  if let .rp :: .semi :: .rc :: tail := more then return (.strict a b,tail)
  let .sign false :: extras := more | none
  let (_,.rp :: .semi :: .rc :: tail) ← diagnostic extras | none
  return (.strict a b,tail)

private def endTest : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (actual,tail) ← expr xs
    let expected := Expr.input (.basic (.shared (.basic (.basic (.scalar (.constant (.flag true)))))))
    return (.same false actual expected,← endTest tail)
  | .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.invoke c,.semi :: .rc :: tail) ← expr xs | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) c,← endTest tail)
  | .dot :: .word which :: .lp :: xs => do
    guard (which == "sameValue" || which == "notSameValue")
    let (a,.comma :: tail) ← expr xs | none
    let (b,more) ← expr tail
    return (.same (which == "notSameValue") a b,← endTest more)
  | _ => none

private def getter : Reader SearchEffects.Program
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .word id ::
      .sign false :: .gt :: .decimal 1 :: .semi :: .rc :: xs => do
    guard (localName id)
    return (⟨[.increment id],.normal (.scalar (.constant .undef))⟩,xs)
  | .word "get" :: .lp :: .rp :: .lc :: xs => SearchEffects.Parser.program xs
  | .word "get" :: .colon :: xs => SearchEffects.Parser.function xs
  | _ => none

private def flags : Reader (Option Bool)
  | .rc :: .rp :: .semi :: tail | .comma :: .rc :: .rp :: .semi :: tail => some (none,tail)
  | .comma :: .word "configurable" :: .colon :: .word b :: .rc :: .rp :: .semi :: tail
  | .comma :: .word "configurable" :: .colon :: .word b :: .comma :: .rc :: .rp :: .semi :: tail => do
    guard (b == "true" || b == "false")
    return (some (b == "true"),tail)
  | _ => none

private def define : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (base,.comma :: rest) ← ConcatScripts.Parser.term xs | none
    guard (SearchEffects.Parser.storage base)
    let (k,.comma :: .lc :: tail) ← key rest | none
    let (program,more) ← getter tail
    let (config,ending) ← flags more
    return (.accessor base k program config,ending)
  | _ => none

private def borrow (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,.dot :: .word "join" :: .gt :: .word "Array" :: .dot :: .word "prototype" ::
    .dot :: .word "join" :: .semi :: tail) ← ConcatScripts.Parser.term xs | none
  guard (SearchEffects.Parser.storage base)
  return (.borrow base .join,tail)

private def write (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,rest) ← ConcatScripts.Parser.term xs
  guard (SearchEffects.Parser.storage base)
  let (k,.gt :: tail) ← property rest | none
  let (v,.semi :: after) ← input tail | none
  return (.write base k v,after)

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "if" :: .lp :: xs => legacy xs
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: rest) ← expr xs | none
    return (.bind true id v,rest)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: rest) ← expr xs | none
    return (.bind false id v,rest)
  | .word "delete" :: xs => do
    let (base,tail) ← ConcatScripts.Parser.term xs
    guard (SearchEffects.Parser.storage base)
    let (k,.semi :: rest) ← property tail | none
    return (.remove base k,rest)
  | xs => do
    if let some stmt := define xs then return stmt
    if let some stmt := borrow xs then return stmt
    if let some stmt := write xs then return stmt
    match xs with
    | .word "function" :: _ | .lc :: _ => none
    | _ => pure ()
    let (.invoke c,.semi :: after) ← expr xs | none
    return (.skip c,after)

def statements : Nat → Tokens → Option (List Statement × Tokens)
  | _,[] => some ([],[])
  | _,.rc :: tail => some ([],.rc :: tail)
  | 0,_ => none
  | fuel+1,xs => do
    let (s,tail) ← statement xs
    if let .word "else" :: .lc :: more := tail then
      let .strict .. := s | none
      let (yes,.rc :: next) ← statements fuel more | none
      let (after,rest) ← statements fuel next
      return (s :: (yes ++ after),rest)
    let (after,rest) ← statements fuel tail
    return (s :: after,rest)

-- In this grammar a written null cannot extend into a new if statement.
def kinds : Lex.Tokens → Tokens
  | [] => []
  | ⟨.word "null",_,_⟩ :: ⟨.word "if",_,true⟩ :: tail =>
    .word "null" :: .semi :: .word "if" :: kinds tail
  | t :: ts => t.kind :: kinds ts

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (ConcatScripts.Parser.adjacent ts)
  let (ss,[]) ← Parser.statements ts.length (Parser.kinds ts) | none
  return ss

end JsProof.Test262.JoinScripts
