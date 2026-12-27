import TestNegativeControlGrammar

/-!
Only enclosing statements contribute transfer destinations. The reader
steps over a label on a finished simple statement without retaining that
label. It descends into an iteration, function or static block only after
the opening brace. No jump can be inferred across an unsupported item.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

private def transfer (stack : List Frame) (kw : Names.Spelled) (tail : Tokens) : Option Facts := do
  if kw.raw "return" then return [.transfer stack .returns]
  guard (kw.raw "break" || kw.raw "continue")
  let name ← match tail with
    | .sign ';' :: _ | .sign '}' :: _ | [] => some none
    | .word w false :: .sign ';' :: _ => some (some w.text)
    | .word _ true :: _ => some none
    | _ => none
  let jump := if kw.raw "break" then Transfer.exits name else .continues name
  return [.transfer stack jump]

private def nested (w : Names.Spelled) (xs : Tokens) : Option Tokens := do
  if w.raw "do" then
    let .sign '{' :: body := xs | none
    return body
  guard (w.raw "for" || w.raw "while")
  let (_, .sign '{' :: body) ← group xs | none
  return body

private def afterIf (ts : Tokens) : Option Tokens := do
  let (_, more) ← group ts
  match more with
  | .word kw _ :: .sign ';' :: rest =>
    guard (kw.raw "return" || kw.raw "break")
    some rest
  | _ => none

private def handler : Tokens → Option Tokens
  | .sign '{' :: .sign '}' :: .word kw _ :: .sign '(' :: .word _ _ :: .sign ')' ::
    .sign '{' :: rest =>
    if kw.raw "catch" then some rest else none
  | .sign '{' :: body@(.word verb _ :: .number false :: .sign ';' :: .sign '}' ::
    .word kw _ :: .sign '(' :: .word _ _ :: .sign ')' :: .sign '{' :: rest) =>
    if verb.raw "throw" && kw.raw "catch" then some rest else some body
  | .sign '{' :: body => some body
  | _ => none

private def openingFunction : Tokens → Option Tokens
  | .sign '(' :: .word fn _ :: .sign '(' :: .sign ')' :: .sign '{' :: body
  | .word fn _ :: .word _ _ :: .sign '(' :: .sign ')' :: .sign '{' :: body =>
    if fn.raw "function" then some body else none
  | _ => none

private def openingStatic : Tokens → Option Tokens
  | .word cls _ :: .word _ _ :: .sign '{' :: .word kw _ :: .sign '{' :: body =>
    if cls.raw "class" && kw.raw "static" then some body else none
  | _ => none

private def labelled (stack : List Frame) (name : String) (ts : Tokens) :
    Option (List Frame × Tokens) := do
  if let some more := simpleStatement ts then return (stack, more)
  match ts with
  | .sign '{' :: rest => some (.named name :: stack, rest)
  | .word w _ :: tail => do return (.loop (some name) :: stack, ← nested w tail)
  | _ => none

def flow : Nat → List Frame → Tokens → Option Facts
  | 0, _, _ => none
  | n + 1, stack, ts => do
    if let some more := simpleStatement ts then return ← flow n stack more
    if let some body := openingFunction ts then return ← flow n (.function :: stack) body
    if let some body := openingStatic ts then return ← flow n (.staticBlock :: stack) body
    match ts with
    | .sign '{' :: rest => flow n stack rest
    | .word label _ :: .sign ':' :: rest => do
      let (next, body) ← labelled stack label.text rest
      flow n next body
    | .word w _ :: tail => do
      if w.raw "try" then return ← flow n stack (← handler tail)
      if w.raw "if" then
        if let some later := afterIf tail then return ← flow n stack later
        let (_, consequent) ← group tail
        return ← flow n stack consequent
      if let some body := nested w tail then return ← flow n (.loop none :: stack) body
      transfer stack w tail
    | _ => none

end JsProof.Test262.Negative.ControlErrors
