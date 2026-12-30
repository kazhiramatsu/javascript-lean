import Test262IdentifierPropsLex

/-!
A definition is admitted only when its string payload agrees with the
key. The return value must start on the return statement's own line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)
open JsProof.Test262.Runtime (Token Tokens Lexeme)

structure Program where
  form : Form
  names : List Text
  array : List Text
  deriving Repr, Lean.ToExpr

def readAssignment (f : Form) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "tokenCodes"] ts
  let (name,t) ← match f with
    | .dot => label (← take [.dot] t)
    | .bracket => do
      let (x,r) ← string (← take [.lb] t)
      pure (x,← take [.rb] r)
    | _ => none
  guard (safe name)
  return (name,← take [.eq,.str name,.semi] t)

def property (f : Form) (ts : Tokens) : Option (Text × Tokens) := do
  if f = .fields then
    let (s,t) ← label ts
    guard (safe s)
    return (s,← take [.colon,.str s] t)
  let (s,t) ← label (← take [.word "set"] ts)
  guard (safe s)
  let t ← take [.lp,.word "value",.rp,.lc,.word "test",.eq,.str s,.semi,.rc,.comma,.word "get"] t
  let (getter,t) ← label t
  guard (getter = s)
  let ⟨.str x,false⟩::t ← take [.lp,.rp,.lc,.word "return"] t | none
  guard (x = s)
  return (s,← take [.semi,.rc] t)

def series (endTag : Lexeme) (item : Tokens → Option (Text × Tokens)) :
    Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some after := take [endTag,.semi] t then return ([],after)
    let (key,tail) ← item t
    if let some after := take [endTag,.semi] tail then return ([key],after)
    let (rest,out) ← series endTag item n (← take [.comma] tail)
    return (key::rest,out)

def assignments (f : Form) : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some _ := take [.word "var",.word "arr"] t then return ([],t)
    let (key,tail) ← readAssignment f t
    let (rest,out) ← assignments f n tail
    return (key::rest,out)

def object (ts : Tokens) : Option (Form × List Text × Tokens) := do
  let (hasTest,t) ← match take [.word "var",.word "test",.semi] ts with
    | some t => some (true,t)
    | none => some (false,ts)
  let t ← take [.word "var",.word "tokenCodes",.eq,.lc] t
  if !hasTest then
    if let some rest := take [.rc,.semi] t then
      let f := if (take [.word "tokenCodes",.dot] rest).isSome then Form.dot else Form.bracket
      return (f,← assignments f (rest.length+1) rest)
  let f := if hasTest then Form.accessor else Form.fields
  return (f,← series .rc (property f) (t.length+1) t)

def message (ending : String) : List Lexeme :=
  [.comma,.str (ascii "Property \""),.plus,.word "propertyName",.plus,
    .str (ascii ("\" " ++ ending)),.rp,.semi]

def statements (form : Form) (ts : Tokens) : Option Unit := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<",
      .word "arr",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc,.word "var",
      .word "propertyName",.eq,.word "arr",.lb,.word "i",.rb,.semi] ts
  let t ← take [.word "assert",.lp,.word "tokenCodes",.dot,.word "hasOwnProperty",.lp,
      .word "propertyName",.rp] t
  let t ← take (message "found") t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "tokenCodes",.lb,
      .word "propertyName",.rb,.comma,.word "propertyName"] t
  let t ← take (message "has correct value") t
  let t ← if form.pair then do
      let r ← take [.word "tokenCodes",.lb,.word "propertyName",.rb,.eq,.number 0,.semi,
        .word "assert",.dot,.word "sameValue",.lp,.word "test",.comma,.word "propertyName"] t
      take (message "sets correct value") r
    else some t
  let [] ← take [.rc] t | none
  pure ()

def parse (ts : Tokens) : Option Program := do
  let (f,names,t) ← object ts
  let t ← take [.word "var",.word "arr",.eq,.lb] t
  let (keys,t) ← series .rb string (t.length+1) t
  statements f t
  return ⟨f,names,keys⟩

end JsProof.Test262.IdentifierProps
