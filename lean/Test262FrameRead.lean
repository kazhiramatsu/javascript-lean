import Test262FrameLogic

/-! Whole scripts. Callback declarations have their own set of names.
The two supported IIFEs have empty parameter lists, so both arguments
objects have the same observable indexed data and length in both modes.
A function expression used only as a value is never run as a callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.FrameScripts
open Objects ArrayCallback

namespace Parser

private def actuals (xs : Tokens) : Option (List SearchScripts.Term × Tokens) := do
  let (items,.rp :: tail) ← SearchScripts.Parser.args SearchScripts.Parser.term xs.length xs | none
  guard (items.length ≤ Arrays.maxLength)
  return (items,tail)

private def capture : Reader Input
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .word "arguments" ::
      .semi :: .rc :: .lp :: xs
  | .lp :: .word "function" :: .word "fun" :: .lp :: .rp :: .lc :: .word "return" ::
      .word "arguments" :: .semi :: .rc :: .lp :: xs => do
    let (items,tail) ← actuals xs
    return (.capture items,tail)
  | _ => none

private def plainName (id : String) : Input := .plain (.basic (.name id))

def input : Reader Input
  | .word "foo" :: .dot :: .word "prototype" :: xs => some (.prototype,xs)
  | .word "eval" :: xs => some (.evaluator,xs)
  | .word "this" :: xs => some (.global,xs)
  | .lc :: .word key :: .colon :: xs => do
    if let some k := field key then
      let (term,.rc :: tail) ← SearchScripts.Parser.term xs | none
      return (.field k term,tail)
    let (v,tail) ← SearchScripts.Parser.input (.lc :: .word key :: .colon :: xs)
    return (.plain v,tail)
  | xs => do
    if let some pair := capture xs then return pair
    if let some (a,tail) := allocation xs then return (.fresh a,tail)
    if let .word id :: rest := xs then
      if variableName id || CallbackScripts.callbackName id || id == "foo" then
        if let some (prop,more) := simple rest then return (.read id prop,more)
        return (plainName id,rest)
    let (value,tail) ← SearchScripts.Parser.input xs
    return (.plain value,tail)

private def target : Reader Target
  | .word "function" :: xs => do
    let (f,tail) ← callback xs
    return (.literal f,tail)
  | .word id :: xs => if CallbackScripts.callbackName id then some (.named id,xs) else none
  | _ => none

private def suffixCall (holder : Input) (m : Method) (xs : Tokens) : Option (Call × Tokens) := do
  let (explicit,rest) ← match xs with
    | .lp :: tail => pure (none,tail)
    | .dot :: .word "call" :: .lp :: tail => do
      let (receiver,.comma :: more) ← input tail | none
      pure (some receiver,more)
    | _ => none
  let (fn,tail) ← target rest
  match tail with
  | .rp :: more => return (⟨m,holder,explicit,fn,[]⟩,more)
  | .comma :: more => do
    let (items,ending) ← SearchScripts.Parser.args input more.length more
    return (⟨m,holder,explicit,fn,items⟩,ending)
  | _ => none

def expr (xs : Tokens) : Option (Expr × Tokens) := do
  let (value,rest) ← input xs
  match rest with
  | .dot :: .word name :: tail => do
    let (c,after) ← suffixCall value (← CallbackScripts.Parser.method name) tail
    return (.call c,after)
  | .word "instanceof" :: .word ctor :: tail =>
    return (.instanceOf value (← prototype ctor),tail)
  | _ => return (.input value,rest)

private def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (e,tail) ← expr xs
    return (.truth e,← endAssertion tail)
  | .dot :: .word name :: .lp :: xs => do
    guard (name == "sameValue" || name == "notSameValue")
    let (x,.comma :: rest) ← expr xs | none
    let (y,tail) ← expr rest
    return (.same (name == "notSameValue") x y,← endAssertion tail)
  | _ => none

private def write : Reader Statement
  | .word name :: xs => do
    let (base,more) ← match name,xs with
      | "foo",.dot :: .word "prototype" :: tail => pure (Input.prototype,tail)
      | _,_ => do
        guard (variableName name || name == "foo")
        pure (plainName name,xs)
    let (k,.gt :: rest) ← simple more | none
    let (e,.semi :: tail) ← expr rest | none
    return (.write base k e,tail)
  | _ => none

private def afterDeclaration : Tokens → Tokens
  | .semi :: xs => xs
  | xs => xs

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "function" :: .word "foo" :: .lp :: .rp :: .lc :: .rc :: xs =>
    some (.constructor,afterDeclaration xs)
  | .word "function" :: .word name :: xs => do
    guard (CallbackScripts.callbackName name)
    let (code,tail) ← callback xs
    return (.declaration name code,afterDeclaration tail)
  | .word "var" :: .word name :: .semi :: xs => do
    guard (variableName name)
    return (.uninitialized name,xs)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (variableName name)
    let (val,.semi :: tail) ← expr xs | none
    return (.bind true name val,tail)
  | .word name :: .gt :: xs => do
    guard (variableName name)
    let (val,.semi :: tail) ← expr xs | none
    return (.bind false name val,tail)
  | .lp :: .word "function" :: .word "fun" :: .lp :: .rp :: .lc :: .word "arg" ::
      .gt :: .word "arguments" :: .semi :: .rc :: .lp :: xs => do
    let (items,.semi :: tail) ← actuals xs | none
    return (.bind false "arg" (.input (.capture items)),tail)
  | xs => do
    if let some stored := write xs then return stored
    match xs with
    | .word "function" :: _ | .lc :: _ => none
    | _ => pure ()
    let (.call c,.semi :: tail) ← expr xs | none
    return (.skip c,tail)

private def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)
  | _, _ => none

-- The only extra ASI rule is a Boolean initializer immediately
-- followed on a new line by a function declaration.
private def tokens : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let insert := match t.kind,ts with
      | .word "false",⟨.word "function",_,true⟩ :: _
      | .word "true",⟨.word "function",_,true⟩ :: _ => true
      | _,_ => false
    t.kind :: (if insert then .semi :: tokens ts else tokens ts)

def all (ts : Lex.Tokens) := statements ts.length (tokens ts)

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := Parser.all ts

end JsProof.Test262.FrameScripts
