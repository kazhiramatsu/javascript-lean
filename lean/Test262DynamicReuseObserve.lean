import Test262DynamicReuseGraph
import Test262DynamicReuseCapabilities

/-!
The Promise.all reaction receives an array whose two entries identify the same namespace in the evaluated cache. Resolve both against the live environment. The Module case additionally reads its actual linked import binding. On success the user then reaction fulfills and a single successful notification follows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicReuse
open Modules (File)
open ModuleLive (V get namespaceKey)
open DynamicOption.Load.Pair (Partial Engine Report ready after Collected Reported)
open ModuleDynamic (returned)

-- Only the stable namespace published as object zero may be observed.
-- The array used by Promise.all has object id one.
def deref (m : Cache) (path : String) : Async.Value → Option V
  | .object 0 => do
    let .value v ← get m.slots ⟨path,namespaceKey⟩ | none
    return v
  | _ => none

def binding (m : Cache) (root x : String) : Option V := do
  let .value v ← get m.slots ⟨root,x⟩ | none
  return v

def compare (m : Cache) (root path : String) (g : Goal) (p : Partial) : Option Bool := do
  let (a,b) ← p.slots.complete
  let u ← deref m path a
  let v ← deref m path b
  let ok := u.same v
  match g with
  | .script => return ok
  | .imported x =>
    let ns ← binding m root x
    return ok && u.same ns && v.same ns

theorem dereferenced {g root dep m} (loaded_ : Loaded g root dep m) :
    deref m dep.name (.object 0) = some (.space dep.name) := by
  rw [deref,loaded_.dynamic]
  rfl

theorem same_binding {x root dep m} (loaded_ : Loaded (.imported x) root dep m) :
    binding m root x = some (.space dep.name) := by
  have same : get m.slots ⟨root,x⟩ = some (.value (.space dep.name)) := loaded_.binding
  rw [binding,same]
  rfl

theorem compared {g root dep m} (loaded_ : Loaded g root dep m)
    {reverse p} (h : Collected reverse p) :
    compare m root dep.name g p = some true := by
  have self : (V.space dep.name).same (.space dep.name) = true :=
    decide_eq_true (show dep.name = dep.name from rfl)
  unfold compare
  refine Objects.Assign.bind_some_iff.mpr ⟨_,h.values,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,dereferenced loaded_,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,dereferenced loaded_,?_⟩
  cases g with
  | script => exact congrArg some self
  | imported x =>
    refine Objects.Assign.bind_some_iff.mpr ⟨_,same_binding loaded_,?_⟩
    rw [self]; rfl

structure Reused (g : Goal) (root path : String) (m : Cache) (reverse together : Bool)
    (p : Partial) (r : Report) : Prop where
  registered : subscribe = DynamicOption.Load.Pair.begin
  order : ready reverse together = some p
  published : Collected reverse p
  asserted : compare m root path g p = some true
  notified : after p true = some r
  received : Reported true r
  success : r.notices = [returned]

theorem reused {g root dep m} (h : Loaded g root dep m) (reverse together : Bool) :
    ∃ p r, Reused g root dep.name m reverse together p r := by
  obtain ⟨p,step,collected⟩ := DynamicOption.Load.Pair.scheduled reverse together
  obtain ⟨r,notify,reported⟩ := DynamicOption.Load.Pair.reported true step
  exact ⟨p,r,rfl,step,collected,compared h collected,notify,reported,reported.calledOnce⟩

end JsProof.Test262.DynamicReuse
