import FlowModuleLocals
import Test262ModuleNamesWorld

/-!
Resolve the named namespace on each access. Membership and erasure
query export presence. Reading also consults the live binding. A write
through a namespace never mutates that binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamesComposition
open ModuleNames (World Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleLive (V)
open ModuleNames (Access)

abbrev Code := Flow.Linear.Code World
abbrev Result := ModuleNamespace.Outcome V

def locals : Flow.Linear.Projection ModuleLive.Env World :=
  Flow.Linear.projection World.locals (fun s t => {s with locals := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def answer : ModuleLive.Completion → Result
  | .value v => .ok v
  | .raised e => .error e

def value (owner x : String) : Code Result :=
  locals.lift answer (ModuleLiveComposition.read ⟨owner,x⟩)

def access (db : Modules.Table) (owner name : String) : Access → Code Result
  | .get => locals.lift answer (ModuleLiveComposition.exported db owner name)
  | .has => locals.lift (fun b => .ok (.scalar (.flag b))) (ModuleLiveComposition.present db owner name)
  | .erase strict =>
    (locals.lift id (ModuleLiveComposition.present db owner name)).bind fun present =>
      fetch (ModuleNamespace.strictResult strict (!present)) fun out => .done out
  | .put strict d =>
    fetch (ModuleNamespace.set owner (.name name) (.scalar d) strict) fun out => .done out

def property (db : Modules.Table) (base : Code Result) (name : String) (op : Access) : Code Result :=
  base.bind fun
    | .error e => .done (.error e)
    | .ok (.space target) => access db target name op
    | _ => .blocked "expected namespace"

def namespaceValue (db : Modules.Table) (owner x : String) : Option String → Code Result
  | none => value owner x
  | some name => property db (value owner x) name .get

def eval (db : Modules.Table) (owner : String) : Term → Code Result
  | .literal d => .done (.ok (.scalar d))
  | .localName x => value owner x
  | .global key => .read fun s => .done (.ok (ModuleNames.lookup key s.properties))
  | .property x via name op => property db (namespaceValue db owner x via) name op
  | .typeOf inner =>
    (eval db owner inner).bind fun
      | .ok v => .done (.ok (ModuleLive.string v.typeName))
      | .error e => .done (.error e)

theorem value_eq (owner x : String) (s : World) :
    effect (value owner x) s = (ModuleNames.value s owner x).map (fun v => (v,s)) := by
  rw [value,Flow.Linear.lift_eq,ModuleLiveComposition.read_eq,ModuleNames.value]
  change (Option.map _ (Option.map _ (ModuleLive.get s.locals ⟨owner,x⟩))) = _
  rcases ModuleLive.get s.locals ⟨owner,x⟩ with _|(_|_) <;> rfl

theorem access_eq (db : Modules.Table) (owner name : String) (op : Access) (s : World) :
    effect (access db owner name op) s =
      (ModuleNames.access db s owner name op).map (fun r => (r,s)) := by
  cases op with
  | get =>
    rw [access,Flow.Linear.lift_eq,ModuleLiveComposition.exported_eq,ModuleNames.access,
      ModuleNamespace.read]
    change (Option.map _ (Option.map _ (ModuleLive.readExport db s.locals owner name))) = _
    rcases ModuleLive.readExport db s.locals owner name with _|(_|_) <;> rfl
  | has =>
    rw [access,Flow.Linear.lift_eq,ModuleLiveComposition.present_eq,ModuleNames.access,
      ModuleNamespace.has]
    cases ModuleLive.hasExport db owner name <;> rfl
  | erase strict =>
    rw [access,Flow.Linear.sequence,Flow.Linear.lift_eq,ModuleLiveComposition.present_eq,
      ModuleNames.access,ModuleNamespace.remove,ModuleNamespace.has]
    rcases ModuleLive.hasExport db owner name with _|(_|_) <;> cases strict <;> rfl
  | put strict d => cases strict <;> rfl

theorem property_eq {base : Code Result} {s : World} {result : Option Result}
    (db : Modules.Table) (name : String) (op : Access)
    (ran : effect base s = result.map (fun v => (v,s))) :
    effect (property db base name op) s =
      (ModuleNamespace.chain result fun
        | .space target => ModuleNames.access db s target name op
        | _ => none).map (fun r => (r,s)) := by
  rw [property,Flow.Linear.sequence,ran]
  cases result with
  | none => rfl
  | some out =>
    cases out with
    | error => rfl
    | ok v =>
      cases v with
      | space target => exact access_eq db target name op s
      | _ => rfl

theorem namespace_eq (db : Modules.Table) (owner x : String) (via : Option String) (s : World) :
    effect (namespaceValue db owner x via) s =
      (ModuleNames.namespaceValue db s owner x via).map (fun r => (r,s)) := by
  cases via with
  | none => exact value_eq owner x s
  | some name => exact property_eq db name .get (value_eq owner x s)

theorem eval_eq (db : Modules.Table) (owner : String) (term : Term) (s : World) :
    effect (eval db owner term) s =
      (ModuleNames.eval db s owner term).map (fun r => (r,s)) := by
  induction term with
  | «global» | literal => rfl
  | localName x => exact value_eq owner x s
  | property x via name op => exact property_eq db name op (namespace_eq db owner x via s)
  | typeOf t ih =>
    rw [eval,Flow.Linear.sequence,ih,ModuleNames.eval]
    rcases ModuleNames.eval db s owner t with _|(_|_) <;> rfl

end JsProof.Test262.ModuleNamesComposition
