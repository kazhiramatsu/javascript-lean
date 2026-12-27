import Test262ModuleNamespaceForOf

/-!
Link exactly the bindings and imports of the parsed namespace program.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding terminate)

def storeTerm (declare : Bool) (ts : Tokens) : Option (Action × Tokens) := do
  let (x,⟨.eq,_⟩ :: rhs) ← binding ts | none
  let (t,after) ← term rhs
  match t with
  | .object | .symbol | .list .. | .apply .descriptor _ _ | .get .. =>
    return (.save declare x t,← terminate after)
  | _ => none

def effect : Reader Action
  | ⟨.word "var",_⟩ :: ts => storeTerm true ts
  | ⟨.word "assert",_⟩ :: ts => do
    let (a,tail) ← assertion ts
    return (.observe a,tail)
  | ts => do
    if let some result := storeTerm false ts then return result
    let (t,more) ← term ts
    match t with
    | .proto (.prevent _) _ | .apply (.define ..) _ _ =>
      return (.perform t,← terminate more)
    | _ => none

def item (ts : Tokens) : Option (List Action × Tokens) := do
  if let some (a,tail) := construction ts <|> collectionDecl ts <|> forLoop ts <|> effect ts then
    return ([a],tail)
  let (cmds,tail) ← ModuleLive.Parse.item ts
  return (cmds.map Action.core,tail)

def actions : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ :: _ => none
  | n+1,ts => do
    let (cmds,tail) ← item ts
    return cmds ++ (← actions n tail)

def unit (file : Modules.File) : Option Unit := do
  guard (Modules.fileFormat file.name == some .javascript)
  let ts ← Scan.tokenize file.source
  let code ← actions ts.length ts
  let u : Unit := ⟨file.name,code⟩
  guard (ModuleNamespace.allowed u)
  return u

def graph (files : List Modules.File) : Option (List Unit) := do
  guard (Modules.distinct (files.map Modules.File.name))
  files.mapM unit

theorem full_source {file u} (ok : unit file = some u) :
    u.name = file.name ∧ ModuleNamespace.allowed u = true ∧
    ∃ ts, Scan.Scanned true (bytes file.source) ts ∧ actions ts.length ts = some u.code := by
  unfold unit at ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨ts,tokens,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨code,read,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,checks,result⟩ := Objects.Assign.bind_some_iff.mp ok
  cases result
  have valid : ModuleNamespace.allowed ⟨file.name,code⟩ = true := by
    cases h : ModuleNamespace.allowed ⟨file.name,code⟩ with
    | true => rfl
    | false =>
      change (guard (ModuleNamespace.allowed ⟨file.name,code⟩ = true) : Option _) = _ at checks
      rw [h] at checks
      cases checks
  exact ⟨rfl,valid,ts,Scan.sound tokens,read⟩

end Parse

end JsProof.Test262.ModuleNamespace
