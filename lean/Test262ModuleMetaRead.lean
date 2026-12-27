import Test262ModuleMetaTests

/-!
Consume the entire token sequence. Block-local var statements use the
same module scope as top-level declarations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def variableDecl (ts : Tokens) : Option ((String × Effect) × Tokens) := do
  let (x,⟨.eq,_⟩ :: rhs) ← binding ts | none
  if let ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: rest := rhs then
    return ((x,.assign x none),← terminate rest)
  let (expr,tail) ← term rhs
  return ((x,.assign x (some expr)),← terminate tail)

def command : Reader Effect
  | ⟨.word "var",_⟩ :: ts => do
    let ((_,e),tail) ← variableDecl ts
    return (e,tail)
  | ⟨.word "assert",_⟩ :: ts => do
    let (a,tail) ← assertion ts
    return (.observe a,tail)
  | ts => do
    if let some (change,tail) := mutation ts then return (.mutate change,tail)
    let rest ← currentTokens ts
    if let some (key,⟨.eq,_⟩ :: rhs) := property rest then
      let (v,tail) ← literal rhs
      return (.mutate (.put key v),← terminate tail)
    return (.evaluate .current,← terminate rest)

def block : Nat → Reader (List Effect)
  | _,⟨.rc,_⟩ :: tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (e,more) ← command ts
    let (es,tail) ← block n more
    return (e :: es,tail)

def functionDecl (ts : Tokens) : Option ((String × Action) × Tokens) := do
  let (name,more) ← binding ts
  let (ret,tail) ← functionBody more
  return ((name,.function name ret),tail)

def exported : Reader (List Action)
  | ⟨.word "var",_⟩ :: ts => do
    let ((x,e),tail) ← variableDecl ts
    return ([.perform e,.link [.publish x x]],tail)
  | ⟨.word "function",_⟩ :: ts => do
    let ((x,a),tail) ← functionDecl ts
    return ([a,.link [.publish x x]],tail)
  | ⟨.lc,_⟩ :: ts => do
    let (items,tail) ← ModuleLive.Parse.namedExports ts
    return ([.link items],tail)
  | _ => none

def action : Reader (List Action)
  | ⟨.word "export",_⟩ :: ts => exported ts
  | ⟨.word "function",_⟩ :: ts => do
    let ((_,f),tail) ← functionDecl ts
    return ([f],tail)
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (.inspect .extensible,⟨.rp,_⟩ :: ⟨.lc,_⟩ :: more) ← inspectMethod ts | none
    let (body,tail) ← block more.length more
    return ([.whenExtensible body],tail)
  | ⟨.semi,_⟩ :: ts => some ([],ts)
  | ts => do
    if let ⟨.word "import",_⟩ :: rest := ts then
      if let some (items,tail) := ModuleLive.Parse.imports rest then
        return ([.link items],tail)
    let (e,tail) ← command ts
    return ([.perform e],tail)

def actions : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (head,tail) ← action ts
    return head ++ (← actions n tail)

def unit (file : Modules.File) : Option Program := do
  guard (Modules.fileFormat file.name == some .javascript)
  let ts ← ModuleNamespace.Scan.tokenize file.source
  let code ← actions ts.length ts
  let u : Program := ⟨file.name,code⟩
  guard (ModuleMeta.admissible u)
  return u

def graph (files : List Modules.File) : Option (List Program) := do
  guard (Modules.distinct (files.map Modules.File.name))
  files.mapM unit

end Parse

end JsProof.Test262.ModuleMeta
