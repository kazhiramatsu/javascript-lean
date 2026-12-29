import Test262ModuleComponentGraph

/-!
The synchronous member has run its body and still belongs to the
unfinished component. Waiting for it means waiting for the cycle root.
In particular the branch cannot evaluate even a missing ordinary
property of the deferred namespace until the component is complete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleComponent
open Values (Datum)
open ModuleSync (ready demand Inputs)
open ModuleFrontier (gather Gathers)
open ModuleDeferred (Cell Linked)

-- The starter is on the active DFS stack when its only non-setup
-- dependency visits it again. The back edge lowers the second index to
-- the first. No async order has been assigned to the starter yet.
structure Cycle where
  root : String
  member : String
  deriving Repr

def Cycle.owner (c : Cycle) (x : String) := if x = c.member then c.root else x

def Cycle.phase (c : Cycle) (complete : Bool) (x : String) : ModuleSync.Phase :=
  if x = c.member then .evaluated complete
  else if x = c.root then
    if complete then .evaluated true else .asynchronous
  else .linked false

def Cycle.waitFor (c : Cycle) (xs : List String) :=
  (xs.map c.owner).filter fun x => match c.phase false x with
    | .asynchronous => true
    | _ => false

theorem member_pending (c : Cycle) :
    c.phase false c.member = .evaluated false ∧ c.owner c.member = c.root := by
  unfold Cycle.phase Cycle.owner
  rw [ite_eq_left rfl,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem member_waits {c : Cycle} (distinct : c.member ≠ c.root) :
    c.waitFor [c.member] = [c.root] := by
  have root : c.phase false c.root = .asynchronous := by
    unfold Cycle.phase
    rw [ite_eq_right (Ne.symm distinct),ite_eq_left rfl]
    rfl
  simp only [Cycle.waitFor,List.map_cons,List.map_nil,(member_pending c).2,
    List.filter_cons,root]
  rfl

def Program.cycle (p : Program) : Cycle := ⟨p.starter.name,p.member.name⟩

def Program.inputs (p : Program) (complete : Bool) : Inputs :=
  ⟨p.db, fun name =>
    if name = p.shared then .evaluated true
    else p.cycle.phase complete name⟩

def Program.dependencies (p : Program) :=
  (gather (p.inputs false) p.middle.code.dep).map p.cycle.waitFor

theorem root_wait {p : Program} (shape : p.shape)
    (deps : gather (p.inputs false) p.middle.code.dep = some [p.member.name]) :
    p.dependencies = some [p.starter.name] := by
  have eq := member_waits (c := p.cycle) (backEdge shape).2.2
  unfold Program.dependencies
  rw [deps,Option.map_some]
  exact congrArg some eq

abbrev Log := List Datum

def dependency (v : Datum) : Linked Log where
  body s := (.ok (),s ++ [v])
  names := []
  binding _ _ := .error .reference

def operation (key : String) (event : Datum) :=
  ModuleDeferred.get (dependency event) (.name key)

theorem read_once {g owner} (allow : ready g owner = some true)
    {k : String} (ordinary : k ≠ "then") (xs : Log) (v : Datum) :
    demand g owner (operation k v) (⟨xs,none⟩ : Cell Log) =
      some (.ok ModuleLive.undef,⟨xs ++ [v],some (.ok ())⟩) := by
  unfold demand
  rw [allow]
  have m : ModuleDeferred.mapped (.name k) = some k := by
    unfold ModuleDeferred.mapped
    rw [ite_eq_right ordinary]
  unfold operation ModuleDeferred.get ModuleDeferred.own
  rw [m]
  rfl

theorem read_again {k : String} (ordinary : k ≠ "then") (xs : Log) (v : Datum) :
    operation k v ⟨xs,some (.ok ())⟩ = (.ok ModuleLive.undef,⟨xs,some (.ok ())⟩) := by
  unfold operation ModuleDeferred.get ModuleDeferred.own
  have m : ModuleDeferred.mapped (.name k) = some k := by
    unfold ModuleDeferred.mapped
    rw [ite_eq_right ordinary]
  rw [m]
  rfl

end JsProof.Test262.ModuleComponent
