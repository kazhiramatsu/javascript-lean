import FlowModuleLiveSlots
import Test262LiveLaws

/-!
Expose namespace membership and reads as separate operations. A
successful ResolveExport is sufficient for membership, while a read
also visits the current slot in the defining module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

def exported (db : Modules.Table) (owner key : String) : Code Reply :=
  .read fun _ => fetch (ModuleLive.lookup db owner key) fun
    | .found target => own target
    | .absent | .ambiguous => .done (.value ModuleLive.undef)

def present (db : Modules.Table) (owner key : String) : Code Bool :=
  .read fun _ => fetch (ModuleLive.lookup db owner key) fun
    | .found _ => .done true
    | .absent | .ambiguous => .done false

def member (db : Modules.Table) (key : String) : V → Code Reply
  | .space owner => exported db owner key
  | .callable _ _ (.classDecl _ (some _)) => .blocked "class static name"
  | .callable _ label _ =>
    insist (key == "name") (.done (.value (ModuleLive.string label)))
  | .scalar .null | .scalar .undef => .done (.raised .typeError)
  | _ => .blocked "unsupported property"

theorem exported_eq (db : Modules.Table) (owner key : String) (s : Env) :
    effect (exported db owner key) s =
      (ModuleLive.readExport db s owner key).map (fun c => (c,s)) := by
  unfold exported ModuleLive.readExport
  rw [effect]
  rcases ModuleLive.lookup db owner key with _|result
  · rfl
  · cases result with
    | found target => exact own_eq target s
    | _ => rfl

theorem present_eq (db : Modules.Table) (owner key : String) (s : Env) :
    effect (present db owner key) s =
      (ModuleLive.hasExport db owner key).map (fun c => (c,s)) := by
  unfold present ModuleLive.hasExport
  rw [effect]
  rcases ModuleLive.lookup db owner key with _|(_|_|_) <;> rfl

theorem member_eq (db : Modules.Table) (key : String) (v : V) (s : Env) :
    effect (member db key v) s = (ModuleLive.member db s key v).map (fun c => (c,s)) := by
  cases v with
  | space owner => exact exported_eq db owner key s
  | callable site label kind =>
    cases kind with
    | classDecl _ name =>
      cases name with
      | some => rfl
      | none => dsimp only [member,ModuleLive.member]; cases key == "name" <;> rfl
    | _ => dsimp only [member,ModuleLive.member]; cases key == "name" <;> rfl
  | scalar d => cases d <;> rfl
  | globalObject => rfl

variable {db : Modules.Table} {owner key : String} {s : Env} {target : Location}

theorem uninitialized_export {writable : Bool}
    (found : ModuleLive.lookup db owner key = some (.found target))
    (waiting : slot target s = some (.direct writable none)) :
    Runs machine (present db owner key) s true s ∧
    Runs machine (member db key (.space owner)) s (.raised .reference) s := by
  obtain ⟨existsName,readName⟩ := ModuleLive.uninitialized_export found waiting
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,present_eq,member,exported_eq,existsName,readName]
  exact ⟨rfl,rfl⟩

theorem hidden_ambiguity (ambiguous : ModuleLive.lookup db owner key = some .ambiguous)
    (s : Env) :
    Runs machine (present db owner key) s false s ∧
    Runs machine (member db key (.space owner)) s (.value ModuleLive.undef) s := by
  obtain ⟨missing,value⟩ := ModuleLive.hidden_ambiguity ambiguous s
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,present_eq,member,exported_eq,missing,value]
  exact ⟨rfl,rfl⟩

theorem changes_visible {old : V}
    (found : ModuleLive.lookup db owner key = some (.found target))
    (cell : slot target s = some (.direct true (some old))) (v : V) :
    ∃ after, Runs machine (exported db owner key) s (.value old) s ∧
      Runs machine (assign target v) s (.value v) after ∧
      Runs machine (exported db owner key) after (.value v) after := by
  obtain ⟨after,first,change,next⟩ := ModuleLive.changes_visible found cell v
  refine ⟨after,?_,assign_iff.mpr change,?_⟩
  · rw [Flow.Linear.runs_iff,exported_eq,first]; rfl
  · rw [Flow.Linear.runs_iff,exported_eq,next]; rfl

end JsProof.Test262.ModuleLiveComposition
