import Test262ComputedReservedSyntax

/-!
Only a bare, empty, ordinary constructor declaration is admitted as an explicit constructor. Duplicates of that declaration are early errors. The same restriction never applies to computed names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedReserved
open Values (Text Datum Number)
open Objects
open Objects.Properties (Fields)
open ComputedOrder (Frame)

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,.standard t::ts => if k = t.lexeme then take ks ts else none
  | _,_ => none

def name : Tokens → Option (Name × Tokens)
  | .standard ⟨.lb,_⟩::.standard ⟨.str s,_⟩::.standard ⟨.rb,_⟩::t => do
    if s = Name.ctor.units then pure (.ctor,t)
    else if s = Name.prototype.units then pure (.prototype,t)
    else none
  | _ => none

def body (ts : Tokens) : Option (Option Nat × Tokens) := do
  let t ← take [.lp,.rp,.lc] ts
  match t with
  | .standard ⟨.rc,_⟩::t => pure (none,t)
  | .standard ⟨.word "return",_⟩::.standard ⟨.number n,false⟩::t =>
    pure (some n,← take [.semi,.rc] t)
  | _ => none

def definition : Tokens → Option (Name × Kind × Tokens)
  | .standard ⟨.word "get",_⟩::t => do
    let (k,t) ← name t
    pure (k,.getter,← take [.lp,.rp,.lc,.rc] t)
  | .standard ⟨.word "set",_⟩::t => do
    let (k,t) ← name t
    let t ← take [.lp,.word "_"] t <|> take [.lp,.word "x"] t
    pure (k,.setter,← take [.rp,.lc,.rc] t)
  | .standard ⟨.star,_⟩::t => do
    let (k,t) ← name t
    pure (k,.generator,← take [.lp,.rp,.lc,.rc] t)
  | ts => do
    let (k,t) ← name ts
    let (result,t) ← body t
    pure (k,.method result,t)

def members : Nat → Bool → Tokens → Option (List Item × Tokens)
  | _,_,.standard ⟨.rc,_⟩::t => some ([],t)
  | 0,_,_ => none
  | n+1,seen,.standard ⟨.word "constructor",_⟩::t => do
    guard (!seen)
    let t ← take [.lp,.rp,.lc,.rc] t
    let (is,t) ← members n true t
    pure (.constructorMethod::is,t)
  | n+1,seen,ts => do
    let (isStatic,t) := match ts with
      | .standard ⟨.word "static",_⟩::t => (true,t)
      | _ => (false,ts)
    let (k,kind,t) ← definition t
    let (is,t) ← members n seen t
    pure (.computed ⟨isStatic,k,kind⟩::is,t)

def declaration (ts : Tokens) : Option (String × List Item × Tokens) := do
  let t ← take [.word "class"] ts
  let .standard ⟨.word id,_⟩::t := t | none
  guard (id = "C" ∨ id = "C4")
  let t ← take [.lc] t
  let (is,t) ← members t.length false t
  guard (!(others is).isEmpty)
  pure (id,is,t)

def message : Tokens → Option Tokens
  | .standard ⟨.comma,_⟩::.standard ⟨.str _,_⟩::t => take [.rp,.semi] t
  | _ => none

def assertions (id : String) (ts : Tokens) : Option Test := do
  let t ← take [.word "assert",.lp,.word id] ts
  let .notEqual::t := t | none
  let t ← take [.word id,.dot,.word "prototype",.dot,.word "constructor"] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word id,
    .lp,.rp,.dot,.word "constructor",.lp,.rp,.comma] (← message t)
  let .standard ⟨.number expected,_⟩::t := t | none
  let [] ← message t | none
  pure (.called expected)

end Read

def parse : Tokens → Option Program
  | .standard ⟨.word "assert",_⟩::t => do
    let t ← Read.take [.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] t
    let (id,is,t) ← Read.declaration t
    let [] ← Read.take [.rc,.rp,.semi] t | none
    pure ⟨id,is,.throws⟩
  | ts => do
    let (id,is,t) ← Read.declaration ts
    let form ← if t.isEmpty then some Test.declaration else Read.assertions id t
    pure ⟨id,is,form⟩

end JsProof.Test262.ComputedReserved
