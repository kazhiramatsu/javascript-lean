import Test262ModuleJSONJobs

/-!
A successful check covers parsing every source and data file,
module linking, evaluation of imported code, all assertions and, when
requested, the complete dynamic import protocol. A contradictory
control must have reached the same final observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects

def finish (g : Graph) (s : World) : Option Result := do
  match g.root.thenCall with
  | some f => asyncRun g f s
  | none =>
    let (b,after) ← synchronous ⟨g,g.root,none⟩ s g.root.steps
    return ⟨b,after,none⟩

def evaluate (g : Graph) : Option Result := do
  let .ready ← Modules.link g.db g.root.file | none
  let s ← before g
  finish g s

def probe (mode : Mode) (files : List Modules.File) : Option Bool := do
  let g ← read mode files
  return (← evaluate g).passed

def check (mode : Mode) (files : List Modules.File) : Bool :=
  (probe mode files).getD false

def Observed (g : Graph) (s : World) (r : Result) : Prop :=
  match g.root.thenCall with
  | some f => Delivered g f s r
  | none =>
    let c := Scope.mk g g.root none
    r.receipt = none ∧ ∃ init a m, g.root.steps = init ++ [a] ∧
      Runs c s init m ∧ a.observation = true ∧ action c m a = some (r.passed,r.after)

structure Execution (g : Graph) (r : Result) : Prop where
  linked : Modules.Links g.db g.root.file .ready
  dependencies : ∃ s, Imports g (start g) g.loaded.deps s ∧ Observed g s r

theorem executed {g r} (ok : evaluate g = some r) : Execution g r := by
  unfold evaluate at ok
  obtain ⟨status,linked,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | ready =>
    obtain ⟨s,prior,ok⟩ := Assign.bind_some_iff.mp ok
    refine ⟨Modules.link_sound linked,⟨s,imports_iff.mp prior,?_⟩⟩
    unfold finish at ok
    unfold Observed
    cases f : g.root.thenCall with
    | some handler => rw [f] at ok; exact delivered ok
    | none =>
      rw [f] at ok
      obtain ⟨⟨b,after⟩,steps,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact ⟨rfl,observed steps⟩
  | _ => contradiction

def Outcome (mode : Mode) (files : List Modules.File) (b : Bool) : Prop :=
  ∃ g r, Reads mode files g ∧ Execution g r ∧ r.passed = b

abbrev Pass (mode : Mode) (files : List Modules.File) := Outcome mode files true

theorem reached {mode files b} (ok : probe mode files = some b) : Outcome mode files b := by
  unfold probe at ok
  obtain ⟨g,input,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨r,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨g,r,read_sound input,executed ran,rfl⟩

theorem sound {mode files} (ok : check mode files = true) : Pass mode files := by
  unfold check at ok
  cases hit : probe mode files with
  | none => rw [hit] at ok; contradiction
  | some b =>
    rw [hit] at ok
    change b = true at ok
    exact reached (ok ▸ hit)

end JsProof.Test262.ModuleJSON
