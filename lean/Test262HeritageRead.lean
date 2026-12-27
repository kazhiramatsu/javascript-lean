import Test262HeritageSyntax

/-!
Read the declaration and the complete derived constructor body. Only a
class expression may use a newline as its implicit statement terminator.
The shared Arrow lexer distinguishes assignment from arrow syntax.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

abbrev Read (α : Type) := Tokens → Option (α × Tokens)

private def primitive : Read Datum
  | ⟨.word "undefined",_,_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_,_⟩ :: ts => some (.null,ts)
  | ⟨.word "false",_,_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "true",_,_⟩ :: ts => some (.flag true,ts)
  | ⟨.text text,_,_⟩ :: ts => some (.text text,ts)
  | ⟨.decimal n,_,_⟩ :: ts =>
    if n ≤ 9007199254740991 then some (.number (.ofNat n),ts) else none
  | _ => none

private def closeBody : Tokens → Option Tokens
  | ⟨.semi,_,_⟩ :: ⟨.rc,_,_⟩ :: ⟨.rc,_,_⟩ :: ts => some ts
  | _ => none

private def noParams : Read Body
  | ⟨.rc,_,_⟩ :: ⟨.rc,_,_⟩ :: ts => some (.empty,ts)
  | ⟨.word "super",_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: ts => do
    return (.superEmpty, ← closeBody ts)
  | ⟨.word "return",_,_⟩ :: tail => do
    let ⟨_,_,false⟩ :: _ := tail | none
    let (v,rest) ← primitive tail
    return (.returns v, ← closeBody rest)
  | _ => none

private def withParam (param : String) : Read Body
  | ⟨.word "super",_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.rp,_,_⟩ :: ts => do
    guard (param = name ∧ Realm.available param = true)
    return (.forward param, ← closeBody ts)
  | _ => none

private def params : Read Body
  | ⟨.rp,_,_⟩ :: ⟨.lc,_,_⟩ :: ts => noParams ts
  | ⟨.word name,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.lc,_,_⟩ :: ts => withParam name ts
  | _ => none

private def body : Read Body
  | ⟨.rc,_,_⟩ :: ts => some (.default,ts)
  | ⟨.word "constructor",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => params ts
  | _ => none

def declarationHead : Tokens → Option (String × Bool × Tokens)
  | ⟨.word "class",_,_⟩ :: ⟨.word name,_,_⟩ :: ts => some (name,false,ts)
  | ⟨.word tag,_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ⟨.word "class",_,_⟩ :: ts =>
    if tag = "const" ∨ tag = "let" ∨ tag = "var" then some (name,true,ts)
    else none
  | _ => none

def declaration (ts : Tokens) : Option (Declaration × Tokens) := do
  let (name,expression,tail) ← declarationHead ts
  guard (classBinding name)
  let ⟨.word "extends",_,_⟩ :: ⟨.word parent,_,_⟩ :: ⟨.lc,_,_⟩ :: rest := tail | none
  let (method,next) ← body rest
  let after ← match next with
    | ⟨.semi,_,_⟩ :: more => some more
    | ⟨.word _,_,line⟩ :: _ => if !expression || line then some next else none
    | [] => some []
    | _ => none
  return (⟨name,parent,expression,method⟩,after)

def localBinding : Read String
  | ⟨.word tag,_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ts => do
    guard (tag = "const" ∨ tag = "let" ∨ tag = "var")
    guard (Realm.available name)
    return (name,ts)
  | _ => none

def argument : Read Arg
  | ⟨.rp,_,_⟩ :: tail => some (.absent,tail)
  | ⟨.decimal n,_,_⟩ :: ⟨.rp,_,_⟩ :: tail =>
    if n ≤ 1024 then some (.natural n,tail) else none
  | ⟨.text value,_,_⟩ :: ⟨.rp,_,_⟩ :: tail => some (.text value,tail)
  | ⟨.lb,_,_⟩ :: ⟨.rb,_,_⟩ :: ⟨.rp,_,_⟩ :: tail => some (.emptyArray,tail)
  | ⟨.lc,_,_⟩ :: ⟨.rc,_,_⟩ :: ⟨.rp,_,_⟩ :: tail => some (.emptyObject,tail)
  | ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.question,_,false⟩ ::
      ⟨.lc,_,_⟩ :: ⟨.rc,_,_⟩ :: ⟨.rp,_,_⟩ :: tail => some (.executor true,tail)
  | ⟨.word "function",_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ ::
      ⟨.lc,_,_⟩ :: ⟨.rc,_,_⟩ :: ⟨.rp,_,_⟩ :: tail => some (.executor false,tail)
  | ⟨.word "new",_,_⟩ :: ⟨.word "ArrayBuffer",_,_⟩ :: ⟨.lp,_,_⟩ ::
      ⟨.decimal n,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.rp,_,_⟩ :: tail =>
    if n ≤ 1024 then some (.freshBuffer n,tail) else none
  | ⟨.word name,_,_⟩ :: ⟨.rp,_,_⟩ :: tail =>
    if Realm.available name then some (.buffer name,tail) else none
  | _ => none

def make : Tokens → Option (String × Arg × Tokens)
  | ⟨.word "new",_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (arg,tail) ← argument ts
    let ⟨.semi,_,_⟩ :: rest := tail | none
    return (name,arg,rest)
  | _ => none

end JsProof.Test262.Heritage
