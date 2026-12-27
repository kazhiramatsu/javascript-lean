import Test262ModuleNamesSyntax

/-!
Global properties capture values. The namespace continues to read live bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open ModuleLive

open ModuleNamespace (Outcome yes abrupt chain)

-- All supported keys are initially absent on the extensible global.
def lookup (key : String) : List (String × V) → V
  | [] => undef
  | (x,v) :: others => if x = key then v else lookup key others

def write (s : World) (owner key x : String) : Option World := do
  let .value v ← get s.locals ⟨owner,x⟩ | none
  return {s with properties := (key,v) :: s.properties}

theorem write_value {s t : World} {owner key x} (h : write s owner key x = some t) :
    ∃ v, get s.locals ⟨owner,x⟩ = some (.value v) ∧
      lookup key t.properties = v ∧ t.locals = s.locals ∧ t.checks = s.checks ∧
      ∀ k, k ≠ key → lookup k t.properties = lookup k s.properties := by
  unfold write at h
  obtain ⟨c,hc,rest⟩ := Objects.Assign.bind_some_iff.mp h
  cases c with
  | raised _ => cases rest
  | value v =>
    cases rest
    refine ⟨v,hc,?_,rfl,rfl,?_⟩
    · rw [lookup,ite_eq_left rfl]
    · intro k neq
      rw [lookup,ite_eq_right (Ne.symm neq)]

def value (s : World) (owner x : String) : Option (Outcome V) := do
  match ← get s.locals ⟨owner,x⟩ with
  | .raised e => abrupt e
  | .value v => yes v

def access (db : Modules.Table) (s : World) (owner name : String) :
    Access → Option (Outcome V)
  | .get => ModuleNamespace.read db s.locals owner (.name name)
  | .has => do yes (.scalar (.flag (← ModuleNamespace.has db owner (.name name))))
  | .erase strict => ModuleNamespace.remove db owner (.name name) strict
  | .put strict d => ModuleNamespace.set owner (.name name) (.scalar d) strict

theorem never_set (db s owner name d) :
    access db s owner name (.put true d) = abrupt .typeError ∧
    access db s owner name (.put false d) = yes (.scalar (.flag false)) := ⟨rfl,rfl⟩

theorem erase_known {db s owner name} (h : ModuleNamespace.has db owner (.name name) = some true) :
    access db s owner name (.erase true) = abrupt .typeError ∧
    access db s owner name (.erase false) = yes (.scalar (.flag false)) := by
  simp only [access,ModuleNamespace.remove,h]
  exact ⟨rfl,rfl⟩

def namespaceValue (db : Modules.Table) (s : World) (owner x : String) :
    Option String → Option (Outcome V)
  | none => value s owner x
  | some name => chain (value s owner x) fun
    | .space parent => access db s parent name .get
    | _ => none

def eval (db : Modules.Table) (s : World) (owner : String) : Term → Option (Outcome V)
  | .literal d => yes (.scalar d)
  | .localName x => value s owner x
  | .global k => yes (lookup k s.properties)
  | .property x via name op => chain (namespaceValue db s owner x via) fun
    | .space target => access db s target name op
    | _ => none
  | .typeOf t => chain (eval db s owner t) fun v => yes (string v.typeName)

def test (db : Modules.Table) (owner : String) (s : World) : Assertion → Option Bool
  | .same equal a b => do
    let .ok left ← eval db s owner a | none
    let .ok right ← eval db s owner b | none
    return left.same right == equal
  | .throws expected t => do
    match ← eval db s owner t with
    | .ok _ => return false
    | .error e => return e == expected

def step (db : Modules.Table) (owner : String) (s : World) : Action → Option World
  | .core cmd => do return {s with locals := ← ModuleLive.step db owner s.locals cmd}
  | .assignGlobal k x => write s owner k x
  | .observe a => do
    let .true ← test db owner s a | none
    return {s with checks := s.checks+1}

def model : ModuleEffects.Model Program Action World :=
  ⟨Program.project,Program.code,fun env => {locals := env},step⟩

end JsProof.Test262.ModuleNames
