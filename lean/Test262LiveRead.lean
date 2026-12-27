import Test262LiveDefinitions
import Test262LiveImports

/-!
Parse every supplied file in full and reject duplicate bindings,
unknown local exports and duplicate filenames before linking.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive
open Values
open JsProof.Test262.Runtime hiding Datum

namespace Parse

def exported : Reader Code
  | ⟨.star,_⟩ :: rest => stars rest
  | ⟨.lc,_⟩ :: rest => namedExports rest
  | ⟨.word "default",_⟩ :: rest => primary rest
  | ts => declaration .named ts

def increment : Reader Code
  | ⟨.lp,_⟩ :: ⟨.word "true",_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ ::
    ⟨.word x,_⟩ :: ⟨.addEq,_⟩ :: ⟨.number 1,_⟩ :: ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: ts => do
    guard (allowed x)
    return ([.increment x],ts)
  | _ => none

def item : Reader Code
  | ⟨.semi,_⟩ :: ts => some ([.empty],ts)
  | ⟨.word "export",_⟩ :: ts => exported ts
  | ⟨.word "import",_⟩ :: ts => imports ts
  | ⟨.word "if",_⟩ :: ts => increment ts
  | ⟨.word "assert",_⟩ :: ts => do
    let (obs,tail) ← assertion ts
    return ([obs],tail)
  | ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard (allowed x)
    let (v,tail) ← expression ts
    return ([.assign x v],← terminate tail)
  | ts => declaration .localDecl ts

def read : Nat → Tokens → Option Code
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, ts => do
    let (cmds,tail) ← item ts
    return cmds ++ (← read n tail)

def one (file : Modules.File) : Option UnitSource := do
  guard (Modules.fileFormat file.name == some .javascript)
  let ts ← Modules.tokenizeModule file.source
  let code ← read ts.length ts
  guard (Modules.admissible (record code))
  return ⟨file.name,code⟩

def graph (files : List Modules.File) : Option Graph := do
  guard (Modules.distinct (files.map Modules.File.name))
  files.mapM one

end Parse

end JsProof.Test262.ModuleLive
