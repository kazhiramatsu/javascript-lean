import Test262EditSyntax

/-! The source decoder consumes all statements. The only writable
method slots are installed from the corresponding intrinsic and the
getClass alias of Object.prototype.toString. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.EditScripts
namespace Parser

private def diagnostic : Reader Expr
  | .lp :: xs => do
    let (value,.rp :: tail) ← expr xs | none
    return (value,tail)
  | xs => expr xs

private def legacy (xs : Tokens) : Option (Statement × Tokens) := do
  let (a,.equal true true :: rest) ← expr xs | none
  let (b,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text message :: more) ← expr rest | none
  if let .rp :: .semi :: .rc :: tail := more then
    return (.strict a b message none,tail)
  let .sign false :: xs := more | none
  let (v,.rp :: .semi :: .rc :: tail) ← diagnostic xs | none
  return (.strict a b message (some v),tail)

private def endTest : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (test,tail) ← expr xs
    return (.truth test,← endTest tail)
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

-- The explicit catch has the same successful path as assert.throws.
-- Require the declared call itself to throw the matching intrinsic
-- error, before the diagnostic or the catch assertion can execute.
private def caught : Reader Statement
  | .lc :: xs => do
    let (.invoke call,.semi :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: rest) ← expr xs | none
    let (_, .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word "e" :: .rp ::
      .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "e" ::
      .word "instanceof" :: .word ctor :: .comma :: .word "true" :: more) ← diagnostic rest | none
    guard (ctor == "RangeError" || ctor == "TypeError")
    let .rc :: tail ← endTest more | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) call,tail)
  | _ => none

private def plain (s : CallbackScripts.Statement) : Bool :=
  match s with
  | .uninitialized .. | .define .. | .setMethod .. | .setPrototype .. => true
  | .write .. => !CallbackScripts.usesCallback s
  | _ => false

private def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "delete" :: .word id :: xs => do
    guard (localName id)
    let (k,.semi :: tail) ← CallbackScripts.Parser.property xs | none
    return (.remove id k,tail)
  | .word "if" :: .lp :: xs => legacy xs
  | .word "try" :: xs => caught xs
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (value,.semi :: tail) ← expr xs | none
    return (.bind true id value,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (value,.semi :: tail) ← expr xs | none
    return (.bind false id value,tail)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word dst :: .gt ::
      .word "Array" :: .dot :: .word "prototype" :: .dot :: .word src :: .semi :: tail => do
    guard (dst = src)
    return (.borrowObject (← method src),tail)
  | .word id :: .dot :: .word "getClass" :: .gt :: .word "Object" :: .dot ::
      .word "prototype" :: .dot :: .word "toString" :: .semi :: tail => do
    guard (localName id)
    return (.installTag id,tail)
  | .word id :: .dot :: .word destination :: .gt :: .word "Array" :: .dot ::
      .word "prototype" :: .dot :: .word source :: .semi :: tail => do
    guard (localName id && destination == source)
    return (.borrow id (← method source),tail)
  | .word "Object" :: .dot :: .word op :: .lp :: .word id :: .rp :: .semi :: tail => do
    guard ((op == "freeze" || op == "preventExtensions") && localName id)
    return (.restrictObject id (op == "freeze"),tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "Array" :: .dot ::
      .word "prototype" :: .comma :: .text k :: .comma :: .lc :: .word "value" :: .colon :: xs => do
    guard (SearchScripts.protectedKey k)
    let (v,.comma :: .word "writable" :: .colon :: .word "false" :: .comma ::
      .word "configurable" :: .colon :: .word "true" :: .rc :: .rp :: .semi :: tail) ←
        SearchEffects.Parser.term xs | none
    return (.fixed (.string k) v,tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word id :: .comma ::
      .text key :: .comma :: .lc :: .word "writable" :: .colon :: .word "false" ::
      .rc :: .rp :: .semi :: tail => do
    guard (localName id && key == Assignments.ascii "length")
    return (.lock id,tail)
  | xs => do
    if let some (s,tail) := CallbackScripts.Parser.statement xs then
      if plain s then return (.setup s,tail)
    match xs with
    | .word "function" :: _ | .lc :: _ => none
    | _ => pure ()
    let (.invoke call,.semi :: tail) ← expr xs | none
    return (.skip call,tail)

-- An else block belongs only to a conditional whose other arm always
-- throws. On a certified path the strict comparison succeeds, and every
-- statement in the else arm runs. Only var bindings are admitted.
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

-- The statement-ending null cannot continue across a var declaration.
-- An explicit LineTerminator is required for this one ASI rule.
def kinds : Lex.Tokens → Tokens
  | [] => []
  | ⟨.word "null",_,_⟩ :: ⟨.word "var",_,true⟩ :: ts =>
    .word "null" :: .semi :: .word "var" :: kinds ts
  | t :: ts => t.kind :: kinds ts

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let (ss,[]) ← Parser.statements ts.length (Parser.kinds ts) | none
  return ss

end JsProof.Test262.EditScripts
