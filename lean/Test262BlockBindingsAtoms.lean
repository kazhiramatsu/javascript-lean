import Test262BlockBindingsPlan

/-!
Parse only a closed set of ordinary identifiers disjoint from intrinsic and helper names. A line terminator after return or throw is never treated as a continuation of the operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def lex := AsyncFromSync.lexAll

namespace Read

def name : Reader String
  | ⟨.word x,_⟩ :: t => do
    guard (["a","b","c","d","x","y","z","u","v","one"].contains x)
    pure (x,t)
  | _ => none

def value : Reader Literal
  | ⟨.number n,_⟩ :: t => do guard (n ≤ 1024); pure (.number n,t)
  | ⟨.str s,_⟩ :: t => some (.text s,t)
  | ⟨.word "undefined",_⟩ :: t => some (.undef,t)
  | ⟨.word "true",_⟩ :: t => some (.flag true,t)
  | ⟨.word "false",_⟩ :: t => some (.flag false,t)
  | _ => none

def atom : Reader Atom := fun ts => do
  match value ts with
  | some (v,t) => pure (.literal v,t)
  | none => do
    let (x,t) ← name ts
    pure (.name x,t)

def expr : Reader Expr := fun ts => do
  let (a,t) ← atom ts
  match t with
  | ⟨.plus,_⟩ :: t => do
    let (b,t) ← atom t
    pure (.add a b,t)
  | _ => pure (.atom a,t)

def items (readItem : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | _+1,⟨.rp,_⟩ :: t => some ([],t)
  | fuel+1,ts => do
    let (a,t) ← readItem ts
    match t with
    | ⟨.rp,_⟩ :: t => pure ([a],t)
    | ⟨.comma,_⟩ :: t => do
      let (a'::rest,t) ← items readItem fuel t | none
      pure (a::a'::rest,t)
    | _ => none

def params := items name 6
def args := items value 6

def assertion : Reader Plan := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (x,t) ← name t
  let (v,t) ← value (← take [.comma] t)
  pure ({code := .step (.check x v),probes := 1},← take [.rp,.semi] t)

def declare (keyword : String) : Reader Plan := fun ts => do
  let (x,t) ← name ts
  match t with
  | ⟨.semi,_⟩ :: t => do
    guard (keyword = "var")
    pure ({vars := [x]},t)
  | ⟨.eq,_⟩ :: t => do
    let (rhs,t) ← expr t
    let t ← take [.semi] t
    if keyword = "var" then pure ({vars := [x],code := .step (.write x rhs)},t)
    else pure ({locals := [⟨x,keyword == "const"⟩],code := .step (.init x rhs)},t)
  | _ => none

def assignment : Reader Plan := fun ts => do
  let (x,t) ← name ts
  let (rhs,t) ← expr (← take [.eq] t)
  pure ({code := .step (.write x rhs)},← take [.semi] t)

def returning : Reader Plan := fun ts => do
  let (e,t) ← expr (← AsyncFromSync.start "return" ts)
  pure ({code := .step (.ret e), leaves := true},← take [.semi] t)

end Read

end JsProof.Test262.BlockBindings
