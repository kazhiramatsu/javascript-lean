import Test262ModuleMetaSyntax
import Test262ModuleNamespaceScan

/-!
Only the syntactic meta property is recognized. A return with a line
terminator before import.meta is outside this function grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def currentTokens : Tokens → Option Tokens
  | ⟨.word "import",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "meta",_⟩ :: rest => some rest
  | _ => none

def property : Reader Text
  | ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: rest => some (ModuleNamespace.units key,rest)
  | ⟨.lb,_⟩ :: ⟨.str k,_⟩ :: ⟨.rb,_⟩ :: rest => some (k,rest)
  | _ => none

def method : Reader String
  | ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word op,_⟩ :: ⟨.lp,_⟩ :: ts => do
    return (op, ← currentTokens ts)
  | _ => none

def inspectMethod (ts : Tokens) : Option (Term × Tokens) := do
  let (op,tail) ← method ts
  if op == "getOwnPropertyDescriptor" then
    let ⟨.comma,_⟩ :: ⟨.str k,_⟩ :: ⟨.rp,_⟩ :: rest := tail | none
    return (.descriptor k,rest)
  let ⟨.rp,_⟩ :: rest := tail | none
  let f ← match op with
    | "isExtensible" => some Inspect.extensible
    | "isSealed" => some .sealedProp
    | "isFrozen" => some .frozen
    | "getPrototypeOf" => some .prototype
    | _ => none
  return (.inspect f,rest)

def functionBody : Reader Bool
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    let (returns,more) := match ts with
      | ⟨.word "return",_⟩ :: tail => (true,tail)
      | _ => (false,ts)
    if returns then
      let ⟨_,false⟩ :: _ := more | none
    let tail ← currentTokens more
    match tail with
    | ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest | ⟨.rc,_⟩ :: rest => return (returns,rest)
    | _ => none
  | _ => none

def term : Reader Term
  | ⟨.word "typeof",_⟩ :: ts => do return (.kind,← currentTokens ts)
  | ⟨.word "delete",_⟩ :: ts => do
    let (key,tail) ← property (← currentTokens ts)
    return (.remove key,tail)
  | ⟨.word "function",_⟩ :: ts => do
    let (true,⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest) ← functionBody ts | none
    return (.immediate,rest)
  | ts => do
    if let some tail := currentTokens ts then
      if let some (k,rest) := property tail then return (.property k,rest)
      return (.current,tail)
    if let some result := inspectMethod ts then return result
    if let some (v,rest) := literal ts then return (.literal v,rest)
    let (x,tail) ← binding ts
    guard (!reserved x)
    if let ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest := tail then return (.call x,rest)
    return (.variable x,tail)

end Parse

end JsProof.Test262.ModuleMeta
