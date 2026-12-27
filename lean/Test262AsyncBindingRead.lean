import Test262BindingCorrect

/-!
Closed Test262 async generator scripts with a single parameter. Check
the declaration or method, its exact call receiver and the entire two-link
observer chain. All binding syntax uses the shared destructuring reader.
The no-LineTerminator restrictions on async and the arrow are explicit.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncBinding
open Destructuring (Reader)
open Destructuring.Read (Callee take variableName variableId ordinary className
  setup parameters receiver argument namedReceiver block)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll

structure Program where
  call : Destructuring.Program
  counter : String
  expected : Nat
  deriving Repr, Lean.ToExpr

-- A named function expression has a private recursive binding. Access
-- through that binding is excluded, as is direct access to an enclosing
-- variable which could have been shadowed by that name.
structure Head where
  fn : Callee
  inner : Option String := none

def method (name : String) (isClass declaration : Bool) : Reader Head
  | k@⟨.word "static",_⟩ :: ⟨.word "async",_⟩ :: star@⟨.star,false⟩ :: rest => do
    guard isClass
    let (fn,ts) ← Destructuring.Read.member name true declaration (k :: star :: rest)
    return ({ fn },ts)
  | ⟨.word "async",_⟩ :: star@⟨.star,false⟩ :: rest => do
    let (fn,ts) ← Destructuring.Read.member name isClass declaration (star :: rest)
    return ({ fn },ts)
  | _ => none

def assigned (owner : String) : Reader Head
  | ⟨.word "class",_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (className owner)
    method owner true false ts
  | ⟨.lc,_⟩ :: ts => do
    guard (variableName owner)
    method owner false false ts
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ts => do
    guard (variableName owner)
    let fn := ordinary owner true false
    match ts with
    | ⟨.word inner,_⟩ :: tail =>
      guard (variableName inner && inner != owner)
      return (⟨fn,some inner⟩,tail)
    | _ => return ({ fn },ts)
  | _ => none

def callee : Reader Head
  | ⟨.word "class",_⟩ :: ⟨.word name,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (className name)
    method name true true ts
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ts => do
    let (name,rest) ← variableId ts
    return ({ fn := ordinary name true true },rest)
  | ⟨.word "var",_⟩ :: ⟨.word owner,_⟩ :: ⟨.semi,_⟩ :: ts => do
    assigned owner (← take [.word owner,.eq] ts)
  | ⟨.word "var",_⟩ :: ⟨.word owner,_⟩ :: ⟨.eq,_⟩ :: ts => assigned owner ts
  | _ => none

def observer (ts : Tokens) : Option (String × Nat) := do
  let ⟨.arrow,false⟩ :: tail ← take [.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,.lp,.rp] ts
    | none
  let ([.compare true (.read name) none (.const (.num n))],rest) ← block tail | none
  let [] ← take [.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] rest
    | none
  return (name,n)

def parse (ts : Tokens) : Option Program := do
  let (init,ts) ← setup (ts.length+1) ts
  let (head,ts) ← callee ts
  let fn := head.fn
  guard fn.site.generator
  let (((pattern,names),body),ts) ← parameters fn ts
  let (instanceName,ts) ← namedReceiver fn ts
  let (arg,ts) ← argument (← receiver fn instanceName ts)
  let (counter,expected) ← observer ts
  let call : Destructuring.Program := {
    setup := init, site := fn.site, pattern, names, argument := arg, body,
    resume := false, expected := none, after := [],
    reserved := fn.owner :: (head.inner.toList ++ instanceName.toList) }
  return ⟨call,counter,expected⟩

end JsProof.Test262.AsyncBinding
