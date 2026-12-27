import Test262ModuleGlobalTerms

/-!
Parse every statement of the module and check the names of all its bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Read

-- In this closed grammar the initializer executes once. The false
-- literal prevents entry to the empty body and there is no update.
def zeroIterations : ModuleLive.Parse.Reader Action
  | ⟨.word "for",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "var",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: rhs) ← ModuleLive.Parse.binding ts | none
    let (d,⟨.semi,_⟩ :: ⟨.word "false",_⟩ :: ⟨.semi,_⟩ :: ⟨.rp,_⟩ ::
      ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: tail) ← ModuleLive.Parse.literal rhs | none
    return (.core (.declaration x (.variable (some (.literal d)))),tail)
  | _ => none

def item (ts : Tokens) : Option (List Action × Tokens) := do
  if let some (a,tail) := capture ts <|> same ts <|> condition ts <|> update ts <|> zeroIterations ts then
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
  guard (u.project.code.all unshadowed && Modules.admissible (record u.project.code))
  return u

def graph (files : List Modules.File) : Option (List Unit) := do
  guard (Modules.distinct (files.map Modules.File.name))
  files.mapM unit

theorem full_source {file u} (ok : unit file = some u) :
    u.name = file.name ∧ u.project.code.all unshadowed = true ∧
    Modules.admissible (record u.project.code) = true ∧
    ∃ ts, Scan.Scanned true (bytes file.source) ts ∧ actions ts.length ts = some u.code := by
  unfold unit at ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨ts,tokens,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨code,read,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,checks,result⟩ := Objects.Assign.bind_some_iff.mp ok
  cases result
  let cmds := (Unit.mk file.name code).project.code
  have both : (cmds.all unshadowed && Modules.admissible (record cmds)) = true := by
    cases h : (cmds.all unshadowed && Modules.admissible (record cmds)) with
    | true => rfl
    | false =>
      change (guard ((cmds.all unshadowed && Modules.admissible (record cmds)) = true) : Option _) = _ at checks
      rw [h] at checks
      cases checks
  obtain ⟨names,adm⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨rfl,names,adm,ts,Scan.from_text tokens,read⟩

end Read

end JsProof.Test262.ModuleGlobal
