import Test262JSONForwardClaimRead

/-! Read the whole Script. The optional repeated function declaration
must have the same global name and checked behavior. Block statements
cannot introduce assignments to the outer replacement bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONForwardReplace
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open GeneratorMeta (ascii)
open Values (Text)

def loop (scope : Scope) : Reader Block
  | .word "for" :: .lp :: .word "const" :: .word x :: .word "of" ::
      .word collection :: .rp :: .lc :: .word "let" :: .word flag :: ts => do
    guard (collection = scope.collection)
    let .word keys :: .eq :: .lb :: ts ← consume [.eq,.word "false",.semi,.word "let"] ts | none
    let (labels,ts) ← JSONReviver.names 257 ts
    let ts ← consume [.semi,.word "if",.lp,.word "typeof",.word x,.same,.str (ascii "object"),
      .rp,.lc,.word keys,.dot,.word "splice",.lp] ts
    let .number start :: ts := ts | none
    let ts ← consume [.comma,.number 0,.comma,.word "#spread",.word "Object",.dot,.word "keys",
      .lp,.word x,.rp,.rp,.semi,.rc,.word "const"] ts
    let .word id :: .eq :: .word "JSON" :: .dot :: .word "parse" :: .lp :: .str source ::
      .comma :: ts := ts | none
    let binding : Binding := ⟨x,flag,"",keys,x::flag::keys::id::scope.names⟩
    let (body,.rp :: .semi :: ts) ← callback binding ts | none
    let (claims,rest) ← assertions scope binding id 65 ts
    guard (!claims.isEmpty)
    return (⟨source,labels,some start,body,claims⟩,rest)
  | _ => none

def direct (scope : Scope) : Reader Block
  | .lc :: .word "let" :: .word index :: .eq :: .number 0 :: .semi :: .word "const" ::
      .word keys :: .eq :: .lb :: ts => do
    let (labels,.semi :: .word "const" :: .word fn :: .eq :: ts) ← JSONReviver.names 257 ts | none
    let binding : Binding := ⟨"","",index,keys,index::keys::fn::scope.names⟩
    let (body,.semi :: ts) ← callback binding ts | none
    match ts with
    | .word "const" :: .word id :: .eq :: .word "JSON" :: .dot :: .word "parse" :: .lp ::
        .str source :: ts =>
      guard (BoundInvocation.distinct (id::binding.outer))
      let ts ← consume [.comma,.word fn,.rp,.semi] ts
      let (claims,rest) ← assertions scope binding id 65 ts
      guard (!claims.isEmpty)
      return (⟨source,labels,none,body,claims⟩,rest)
    | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "JSON" ::
        .dot :: .word "parse" :: .lp :: .str source :: ts =>
      let ts ← consume [.comma,.word fn,.rp] ts
      let (claim,.rc :: rest) ← arrayExpectation "" ts | none
      return (⟨source,labels,none,body,[claim]⟩,rest)
    | _ => none
  | _ => none

def sections (scope : Scope) : Nat → Input → Option (List Block)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    if let .word "function" :: _ := ts then
      let (name,ts) ← JSONSourceHelpers.compareBody ts
      guard (name = scope.helper)
      sections scope n ts
    else
      let (sectionBody,ts) ← loop scope ts <|> direct scope ts
      return sectionBody :: (← sections scope n ts)

-- §12.10. The direct callback expression ends in `return value; }`.
-- A following declaration or assertion cannot continue that expression.
-- Insert only at a line terminator. Preserve all line flags, including
-- the no-LineTerminator restriction after return and before postfix ++.
def callbackASI : Runtime.Tokens → Runtime.Tokens
  | ⟨.word "return",a⟩ :: ⟨.word v,false⟩ :: ⟨.semi,b⟩ :: ⟨.rc,c⟩ :: ⟨.word w,true⟩ :: ts =>
    let tail := ⟨Runtime.Lexeme.word w,true⟩ :: callbackASI ts
    let rest := if w == "const" || w == "assert" then ⟨.semi,false⟩ :: tail else tail
    ⟨.word "return",a⟩ :: ⟨.word v,false⟩ :: ⟨.semi,b⟩ :: ⟨.rc,c⟩ :: rest
  | t :: ts => t :: callbackASI ts
  | [] => []

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (scope,inputs,ts) ← preamble (← JSONSourceLex.input (callbackASI tokens))
  let blocks ← sections scope 65 ts
  guard (!blocks.isEmpty)
  return ⟨inputs,blocks⟩

end JsProof.Test262.JSONForwardReplace
