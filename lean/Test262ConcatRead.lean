import Test262ConcatSyntax

/-! Require complete declarations, effects and assertions. The only
implicit separator is a line break between a closing parenthesis and
a new assert statement. Commas within writes preserve sequencing. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.ConcatScripts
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
    let expected := Expr.input (.shared (.basic (.basic (.scalar (.constant (.flag true))))))
    return (.same false actual expected,← endTest tail)
  | .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.invoke c,.semi :: .rc :: tail) ← expr xs | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) c,← endTest tail)
  | .dot :: .word which :: .lp :: xs => do
    guard (which == "sameValue" || which == "notSameValue" || which == "compareArray")
    let (a,.comma :: tail) ← expr xs | none
    let (b,more) ← expr tail
    let statement := if which = "compareArray" then Statement.matches a b
      else Statement.same (which == "notSameValue") a b
    return (statement,← endTest more)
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
    let (base,.comma :: rest) ← place xs | none
    let (k,.comma :: .lc :: tail) ← descriptorKey rest | none
    let (program,more) ← getter tail
    let (config,ending) ← flags more
    return (.accessor base k program config,ending)
  | _ => none

private def borrow (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,.dot :: .word "concat" :: .gt :: .word "Array" :: .dot :: .word "prototype" ::
    .dot :: .word "concat" :: .semi :: tail) ← term xs | none
  guard (SearchEffects.Parser.storage base)
  return (.borrow base,tail)

private def write (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,rest) ← place xs
  let (k,.gt :: tail) ← property rest | none
  let (v,ending) ← input tail
  return (.write base k v,ending)

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "if" :: .lp :: xs => legacy xs
  | .word "var" :: .word id :: .semi :: xs => do
    guard (localName id)
    return (.empty id,xs)
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: rest) ← expr xs | none
    return (.bind true id v,rest)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: rest) ← expr xs | none
    return (.bind false id v,rest)
  | .word "delete" :: xs => do
    let (base,tail) ← place xs
    let (k,.semi :: rest) ← property tail | none
    return (.remove base k,rest)
  | .word id :: .dot :: .word "getClass" :: .gt :: .word "Object" :: .dot ::
      .word "prototype" :: .dot :: .word "toString" :: .semi :: xs => do
    guard (localName id)
    return (.installTag id,xs)
  | xs => do
    if let some stmt := define xs then return stmt
    if let some stmt := borrow xs then return stmt
    match xs with
    | .word "function" :: _ | .lc :: _ => none
    | _ => pure ()
    let (.invoke c,.semi :: after) ← expr xs | none
    return (.skip c,after)

def statements : Nat → Bool → Reader (List Statement)
  | _,comma,[] => if comma then none else some ([],[])
  | 0,_,_ => none
  | n+1,comma,xs => do
    if let some (action,.comma :: tail) := write xs then
      let (rest,after) ← statements n true tail
      return (action :: rest,after)
    if let some (action,.semi :: tail) := write xs then
      let (rest,after) ← statements n false tail
      return (action :: rest,after)
    guard (!comma)
    let (s,tail) ← statement xs
    let (rest,after) ← statements n false tail
    return (s :: rest,after)

def kinds : Lex.Tokens → Tokens
  | [] => []
  | ⟨.rp,_,_⟩ :: ⟨.word "assert",_,true⟩ :: tail =>
    .rp :: .semi :: .word "assert" :: kinds tail
  | t :: ts => t.kind :: kinds ts

-- In the admitted numeric getter, += must be one contiguous punctuator.
def adjacent : Lex.Tokens → Bool
  | ⟨.sign false,i,_⟩ :: ⟨.gt,j,_⟩ :: ts => decide (j = i+1) && adjacent ts
  | _ :: ts => adjacent ts
  | [] => true

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (Parser.adjacent ts)
  let (ss,[]) ← Parser.statements ts.length false (Parser.kinds ts) | none
  return ss

end JsProof.Test262.ConcatScripts
