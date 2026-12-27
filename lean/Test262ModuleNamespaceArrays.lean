import Test262ModuleNamespaceClass

/-!
Private arrays of strings, array spread and bounded numeric loops over their lengths.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding terminate)

def strings : Nat → Reader (List String)
  | _,⟨.rb,_⟩ :: ts => some ([],ts)
  | n+1,⟨.str text,_⟩ :: ts => do
    let x ← quotedKey text
    match ts with
    | ⟨.rb,_⟩ :: tail => return ([x],tail)
    | ⟨.comma,_⟩ :: more =>
      let (xs,tail) ← strings n more
      return (x::xs,tail)
    | _ => none
  | _,_ => none

def collectionDecl : Reader Action
  | ⟨.word "const",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: ⟨.lb,_⟩ :: rest) ← binding ts | none
    let (entries,more) ← strings rest.length rest
    return (.collection x entries,← terminate more)
  | _ => none

-- A lexical loop variable is still uninitialized while its iterable
-- is being evaluated. Exclude references to that name in the iterable.
def keyList (binder : String) : Nat → Reader (List KeyExpr)
  | _,⟨.rb,_⟩ :: tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (k,rest) ← key ts
    if let .variable x := k then guard (binder != x)
    match rest with
    | ⟨.rb,_⟩ :: tail => return ([k],tail)
    | ⟨.comma,_⟩ :: more =>
      let (ks,tail) ← keyList binder n more
      return (k::ks,tail)
    | _ => none

def seqValue (binder : String) : Reader Sequence
  | ⟨.lb,_⟩ :: ⟨.same,_⟩ :: rest => do
    let (x,⟨.comma,_⟩ :: more) ← binding rest | none
    guard (x != binder)
    let (ks,tail) ← keyList binder more.length more
    return (.spread x ks,tail)
  | ⟨.lb,_⟩ :: rest => do
    let (ks,tail) ← keyList binder rest.length rest
    return (.inlineKeys ks,tail)
  | ts => do
    let (x,tail) ← binding ts
    guard (x != binder)
    return (.saved x,tail)

def seqExpr (binder : String) : Reader Sequence
  | ⟨.lp,_⟩ :: ts => do
    let (xs,⟨.rp,_⟩ :: tail) ← seqValue binder ts | none
    return (xs,tail)
  | ts => seqValue binder ts

-- The only message expressions admitted here are side-effect-free
-- primitive conversions in the original unmodified realm.
def closeWith (x : String) : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.plus,_⟩ :: ⟨.word y,_⟩ :: ⟨.dot,_⟩ ::
      ⟨.word "toString",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.rp,_⟩ :: tail
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.plus,_⟩ :: ⟨.word "String",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.word y,_⟩ :: ⟨.rp,_⟩ :: ⟨.rp,_⟩ :: tail
  | ⟨.comma,_⟩ :: ⟨.word "String",_⟩ :: ⟨.lp,_⟩ :: ⟨.word y,_⟩ ::
      ⟨.rp,_⟩ :: ⟨.plus,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: tail => do
    guard (x == y)
    terminate tail
  | ts => ModuleLive.Parse.closeAssertion ts

def repeatBody (x : String) : Reader (Path × Runtime.Error)
  | ⟨.lc,_⟩ :: ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.word ex,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (ex == "TypeError" || ex == "ReferenceError")
    let e ← Runtime.errorName ex
    let (.freeze p,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest) ← basic ts | none
    guard (p.root != x)
    let ⟨.rc,_⟩ :: tail ← closeWith x rest | none
    return ((p,e),tail)
  | _ => none

def repeatLoop (ts : Tokens) : Option (Action × Tokens) := do
  let (i,⟨.eq,_⟩ :: ⟨.number start,_⟩ :: ⟨.semi,_⟩ :: ⟨.word j,_⟩ ::
      ⟨.addEq,_⟩ :: rest) ← binding ts | none
  let (xs,⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ⟨.plus,_⟩ :: ⟨.number extra,_⟩ ::
    ⟨.semi,_⟩ :: ⟨.word k,_⟩ :: ⟨.increment,false⟩ :: ⟨.rp,_⟩ :: body) ← binding rest | none
  guard (unshadowed i && i == j && i == k && i != xs)
  let ((p,e),tail) ← repeatBody i body
  return (.retry xs start extra p e,tail)

end Parse

end JsProof.Test262.ModuleNamespace
