import Test262ModuleNamesItems
import Test262ModuleNamesAssertions

/-!
The Module goal excludes legacy HTML comments even at a line boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def action : Reader (List Action)
  | ⟨.word "assert",_⟩ :: ts => do
    let (a,tail) ← assertion ts
    return ([.observe a],tail)
  | ⟨.word "import",_⟩ :: ts => do
    let (items,tail) ← imports ts
    return (items.map Action.core,tail)
  | ⟨.word "export",_⟩ :: ts => do
    let (items,tail) ← exports ts
    return (items.map Action.core,tail)
  | ⟨.semi,_⟩ :: ts => some ([],ts)
  | ts => do
    if let some (k,⟨.eq,_⟩ :: more) := globalName ts then
      let (x,tail) ← binding more
      return ([.assignGlobal k x],← terminate tail)
    if let some (x,⟨.eq,_⟩ :: more) := binding ts then
      let (d,tail) ← literal more
      return ([.core (.assign x (.literal d))],← terminate tail)
    let (items,tail) ← ModuleLive.Parse.declaration .localDecl ts
    return (items.map Action.core,tail)

def actions : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (items,tail) ← action ts
    return items ++ (← actions n tail)

def unit (file : Modules.File) : Option Program := do
  guard (Modules.fileFormat file.name == some .javascript)
  let data := bytes file.source
  let ts ← Lex.scan false (data.length + 1) true data
  let code ← actions ts.length ts
  let u : Program := ⟨file.name,code⟩
  guard (ModuleNames.admissible u)
  return u

def graph (files : List Modules.File) : Option (List Program) := do
  guard (Modules.distinct (files.map Modules.File.name))
  files.mapM unit

theorem full_source {file u} (ok : unit file = some u) :
    u.name = file.name ∧ ModuleNames.admissible u = true ∧
    ∃ ts, Lex.Scanned false true (bytes file.source) ts ∧ actions ts.length ts = some u.code := by
  unfold unit at ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨ts,tokens,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨code,read,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,checks,result⟩ := Objects.Assign.bind_some_iff.mp ok
  cases result
  have valid : ModuleNames.admissible ⟨file.name,code⟩ = true := by
    cases h : ModuleNames.admissible ⟨file.name,code⟩ with
    | true => rfl
    | false =>
      change (guard (ModuleNames.admissible ⟨file.name,code⟩ = true) : Option _) = _ at checks
      rw [h] at checks
      cases checks
  exact ⟨rfl,valid,ts,Lex.scan_sound tokens,read⟩

end Parse

end JsProof.Test262.ModuleNames
