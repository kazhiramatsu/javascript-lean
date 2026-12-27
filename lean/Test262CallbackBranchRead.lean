import Test262Callback

/-! Nested conditional callback bodies for ordinary array methods.
Every if consumes exactly one statement per arm, so a dangling else
binds to the nearest if. Falling off a block continues the enclosing
callback. An explicit return, including a bare return, terminates it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.BranchScripts
open CallbackScripts

abbrev Statement := CallbackScripts.Statement
abbrev lexAll := CallbackScripts.lexAll
abbrev Reader := CallbackScripts.Parser.Reader
abbrev Tokens := CallbackScripts.Parser.Tokens

private def terminal : Reader Body
  | .word "return" :: .semi :: xs => some (.finish .empty,xs)
  | .word "return" :: .rc :: xs => some (.finish .empty,.rc :: xs)
  | .word "return" :: xs => do
    let (e,tail) ← CallbackScripts.Parser.formula xs
    return (.finish (.value e),← CallbackScripts.Parser.endOp tail)
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .rp :: xs
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .text _ :: .rp :: xs => do
    return (.finish (.fail (← SearchEffects.Parser.errorKind ctor)),← CallbackScripts.Parser.endOp xs)
  | xs => do
    let (effect,tail) ← CallbackScripts.Parser.action xs
    return (.actions [effect],tail)

-- The false mode reads the remainder of a braced block. True reads one
-- statement, including a full nested if or a whole braced block.
private def body : Nat → Bool → Reader Body
  | 0, _, _ => none
  | _+1, false, .rc :: tail => some (.actions [],tail)
  | fuel+1, false, xs => do
    let (first,tail) ← body fuel true xs
    if let .rc :: rest := tail then return (first,rest)
    if let .finish _ := first then return ← none
    let (more,rest) ← body fuel false tail
    return (.seq first more,rest)
  | fuel+1, true, .lc :: xs => body fuel false xs
  | fuel+1, true, .word "if" :: .lp :: xs => do
    let (test,.rp :: tail) ← CallbackScripts.Parser.formula xs | none
    let (yes,after) ← body fuel true tail
    if let .word "else" :: rest := after then
      let (no,ending) ← body fuel true rest
      return (.branch test yes no,ending)
    return (.branch test yes (.actions []),after)
  | _+1, true, xs => terminal xs

def callback : Reader Callback
  | .lp :: xs => do
    let (params,.lc :: rest) ← SearchScripts.Parser.args CallbackScripts.Parser.parameter xs.length xs | none
    guard params.Nodup
    let (code,tail) ← body (2*rest.length+1) false rest
    return (⟨params,code⟩,tail)
  | _ => none

def statement : Reader Statement
  | .word "function" :: .word id :: xs => do
    guard (callbackName id)
    let (code,tail) ← callback xs
    match tail with
    | .semi :: rest => return (.declaration id code,rest)
    | _ => return (.declaration id code,tail)
  | xs => CallbackScripts.Parser.statement xs

private def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)

def hasCondition : Body → Bool
  | .branch .. => true
  | .seq first rest => hasCondition first || hasCondition rest
  | _ => false

def conditional : Statement → Bool
  | .declaration _ f => hasCondition f.body
  | _ => false

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← statements ts.length (ts.map Lex.Token.kind)
  guard (ss.any conditional)
  return ss

def check := CallbackScripts.check

theorem conditioned {ts : Lex.Tokens} {ss : List Statement} (parsed : parse ts = some ss) :
    ss.any conditional = true := by
  unfold parse at parsed
  obtain ⟨items,_,rest⟩ := Objects.Assign.bind_some_iff.mp parsed
  cases hit : items.any conditional with
  | false => rw [hit] at rest; cases rest
  | true =>
    rw [hit] at rest
    cases rest
    exact hit

end JsProof.Test262.BranchScripts
