import Test262SmAsyncConstructRealm

/-!
Full Script reader. A literal creates f1 and an extra anonymous prototype witness. Each dynamic call has a verified list of plain distinct ASCII binding identifiers and the exact async function body. An unrecognized body is unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

inductive Via where
  | call | construct
  deriving Repr, Lean.ToExpr

def Via.target : Via → Option ObjectId
  | .call => none
  | .construct => some ctor

def target (via : Via) := via.target.getD ctor

theorem effective (via) : target via = ctor := by cases via <;> rfl

structure Build where
  name : String
  via : Via
  parameters : List String
  expected : Nat
  deriving Repr, Lean.ToExpr

def Build.legal (b : Build) := b.parameters.all Destructuring.Read.variableName &&
  decide b.parameters.Nodup && decide (b.parameters.length ≤ 32)

structure Program where
  title : Text
  arity : Nat
  rows : List Build
  deriving Repr, Lean.ToExpr

def literal (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨.word "async",_⟩::⟨.word "function",false⟩::t => take [.lp,.rp,.lc,.rc] t
  | _ => none

def eqPrefix : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def inherits (ts : Tokens) (base : String) (slot : String) (ref : String) :=
  take (eqPrefix ++ [.word base,.dot,.word slot,.comma,.word ref,.rp,.semi]) ts

def lengthOf (ts : Tokens) (x : String) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken (←take (eqPrefix ++ [.word x,.dot,.word "length",.comma]) ts)
  pure (n,←take [.rp,.semi] t)

def prototype (ts : Tokens) (name : Option String) : Option Tokens := do
  let t ← take (eqPrefix ++ [.word "Object",.dot,.word "getPrototypeOf",.lp]) ts
  let u ← match name with
    | none => literal t
    | some x => take [.word x] t
  take [.rp,.comma,.word "AsyncFunctionPrototype",.rp,.semi] u

def head (ts : Tokens) : Option (Text × Nat × Tokens) := do
  let t ← literal (←take [.word "var",.word "f1",.eq] ts)
  let u ← take [.semi,.word "var",.word "AsyncFunction",.eq,.word "f1",.dot,.word "constructor",
    .semi,.word "var",.word "AsyncFunctionPrototype",.eq,.word "AsyncFunction",.dot,
    .word "prototype",.semi] t
  let (title,v) ← textToken (←take (eqPrefix ++ [.word "AsyncFunction",.dot,.word "name",.comma]) u)
  let (n,w) ← lengthOf (←take [.rp,.semi] v) "AsyncFunction"
  pure (title,n,←inherits (←prototype w none) "AsyncFunctionPrototype" "constructor" "AsyncFunction")

def body := ascii "await 1"

def arguments : Nat → Tokens → Option (List String × Tokens)
  | 0,_ => none
  | _+1,⟨.str source,_⟩::⟨.rp,_⟩::ts => do
    guard (source = body)
    pure ([],ts)
  | n+1,⟨.str source,_⟩::⟨.comma,_⟩::ts => do
    guard (source.all (fun x => x < 128))
    let id := String.ofList (ScopeEval.Inner.code source)
    guard (ascii id = source)
    let (rest,t) ← arguments n ts
    pure (id::rest,t)
  | _+1,_ => none

def row (x : String) (ts : Tokens) : Option (Build × Tokens) := do
  let t ← take [.word "var",.word x,.eq] ts
  let newToken := take [.word "new"] t
  let via := if newToken.isSome then Via.construct else Via.call
  let (ps,u) ← arguments 33 (←take [.word "AsyncFunction",.lp] (newToken.getD t))
  let v ← inherits (←take [.semi] u) x "constructor" "AsyncFunction"
  let (n,w) ← lengthOf v x
  let b : Build := ⟨x,via,ps,n⟩
  guard b.legal
  pure (b,←prototype w (some x))

def parse (ts : Tokens) : Option Program := do
  let (title,n,t) ← head ts
  let (a,u) ← row "f2" t
  let (b,v) ← row "f3" u
  let (c,[]) ← row "f4" v | none
  pure ⟨title,n,[a,b,c]⟩

end JsProof.Test262.SmAsyncConstruct
