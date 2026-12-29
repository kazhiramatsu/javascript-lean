import Test262UsingNameLex
import Test262UsingNameForm
import Test262UsingScopeRead

/-!
Parse the assignment and both possible declaration contexts. Guard the insertion point after the function expression. Keep the comma expression distinct from a parenthesized anonymous definition. The static name method is required in the third class.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open AsyncFromSync (take start textToken)
open GeneratorMeta (ascii)

def extension (t : Tokens) : Option Tokens := do
  let t ← take [.word "Function",.dot,.word "prototype",.lb,.word "Symbol",.dot,.word "dispose",
    .rb,.eq,.word "function",.lp,.rp,.lc,.rc] t
  if let some rest := take [.semi] t then return rest
  let hd::_ := t | none
  guard hd.line
  return t

def binding (a : Bool) (name : String) (t : Tokens) : Option Tokens := do
  let t ← if a then start "await" t else some t
  take [.word name,.eq] (← start "using" t)

def arrow (a : Bool) (t : Tokens) : Option (Form × Tokens) := do
  let t ← take [.lp,.rp] (← binding a "arrow" t)
  return (.arrow,← take [.arrow,.lc,.rc,.semi] (← AsyncFromSync.tight t))

def pair (a gen : Bool) (t : Tokens) : Option (Form × Tokens) := do
  let x := if gen then "xGen" else "xFn"
  let y := if gen then "gen" else "fn"
  let site := if gen then Form.generator else Form.regular
  let head := if gen then [Runtime.Lexeme.word "function",.star] else [.word "function"]
  let t ← take head (← binding a x t)
  let t ← take [.word "x",.lp,.rp,.lc,.rc,.semi] t
  let t ← take head (← binding a y t)
  return (site,← take [.lp,.rp,.lc,.rc,.semi] t)

def cover (a : Bool) (t : Tokens) : Option (Form × Tokens) := do
  let tail := [Runtime.Lexeme.word "function",.lp,.rp,.lc,.rc,.rp,.semi]
  let t ← take [.lp,.number 0,.comma] (← binding a "xCover" t)
  let t ← binding a "cover" (← take tail t)
  return (.cover,← take tail (← take [.lp] t))

def staticDispose (a : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "static"] t
  let t ← if a then start "async" t else some t
  let name := if a then "asyncDispose" else "dispose"
  take [.lb,.word "Symbol",.dot,.word name,.rb,.lp,.rp,.lc,.rc,.rc,.semi] t

def classes (a : Bool) (t : Tokens) : Option (Form × Tokens) := do
  let t ← take [.word "class",.word "x",.lc] (← binding a "xCls" t)
  let t ← binding a "cls" (← staticDispose a t)
  let t ← staticDispose a (← take [.word "class",.lc] t)
  let t ← take [.word "class",.lc,.word "static",.word "name",.lp,.rp,.lc,.rc]
    (← binding a "xCls2" t)
  return (.classes,← staticDispose a t)

def negative (method : Bool) (x : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← if method then take [.word "assert",.dot,.word "notSameValue",.lp] t
    else take [.word "assert",.lp] t
  let t ← take [.word x,.dot,.word "name"] t
  let (v,t) ← textToken (← take [if method then .comma else .word "!=="] t)
  return (v,← take [.rp,.semi] t)

def negatives (method : Bool) : List String → Tokens → Option (List Text × Tokens)
  | [],t => some ([],t)
  | x::xs,t => do
    let (v,t) ← negative method x t
    let (vs,t) ← negatives method xs t
    return (v::vs,t)

def helper (name x : String) (t : Tokens) :=
  take [.word name,.lp,.word x,.comma,.str (ascii "name"),.rp,.semi] t

def positive (x : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.dot,.word "name",.comma] t
  let (v,t) ← textToken t
  let t ← helper "verifyNotEnumerable" x (← take [.rp,.semi] t)
  let t ← helper "verifyNotWritable" x t
  return (v,← helper "verifyConfigurable" x t)

def forms (ext a : Bool) (t : Tokens) :=
  if ext then arrow a t <|> pair a false t <|> pair a true t <|> cover a t
  else classes a t

end Read

def parse (t : Tokens) : Option Program := do
  let ext := Read.extension t
  let t := ext.getD t
  let head := UsingScope.Read.asyncHead t
  let t ← if let some ts := head then some ts else AsyncFromSync.take [.lc] t
  let (form,t) ← Read.forms ext.isSome head.isSome t
  let (vs,t) ← Read.negatives (!ext.isSome) form.negative t
  let (value,t) ← Read.positive form.focus t
  let tail := if head.isSome then [Runtime.Lexeme.rc,.rp,.semi] else [.rc]
  let [] ← AsyncFromSync.take tail t | none
  return ⟨head.isSome,form,vs,value⟩
end JsProof.Test262.UsingName
