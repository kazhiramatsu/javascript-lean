import Test262ParameterScopeLayout

/-!
Late writes observe the same cells through the closure's retained environment
identities. The body write has no path to the outer destination and an outer
write leaves the body variable intact.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

def Store.patch (s : Store) (r : Region) (x : String) : Option Datum → Store
  | none => s
  | some v => s.put r x (some (.value v))

theorem Store.patch_elsewhere (s : Store) {r q : Region} (different : q ≠ r)
    (x y : String) (v : Option Datum) :
    (s.patch r x v).slot q y = s.slot q y := by
  cases v with
  | none => rfl
  | some _ => exact s.put_elsewhere different _ _ _

theorem Store.patch_distinct (s : Store) (r : Region) {x y} (different : y ≠ x)
    (v : Option Datum) : (s.patch r x v).slot r y = s.slot r y := by
  cases v with
  | none => rfl
  | some _ => exact s.put_distinct _ different _

theorem Store.patch_here (s : Store) (r : Region) (x : String) (v : Option Datum)
    (old : Datum) (current : s.slot r x = some (some (.value old))) :
    (s.patch r x v).slot r x = some (some (.value (v.getD old))) := by
  cases v with
  | none => exact current
  | some _ => exact s.put_here ..

variable {p : Program} {r : Report}

theorem Executed.final_state (ran : Executed p r) :
    r.final = r.returned.patch .global p.outer p.after := by
  have changed := ran.outerUpdate
  cases value : p.after with
  | none =>
    rw [value] at changed
    exact (Option.some.inj changed).symm
  | some _ =>
    rw [value] at changed
    exact global_write changed

theorem Executed.saved_variable (ran : Executed p r) (ok : p.valid = true) :
    r.saved.slot .variable p.localName = some (some (.value p.localValue)) := by
  rw [ran.saved_state ok,Store.put_elsewhere _ (by decide : Region.variable ≠ Region.global),
    ran.local_state,Store.put_here]

theorem Executed.returned_state (ran : Executed p r) (ok : p.valid = true) :
    r.returned = r.saved.patch .variable p.localName p.later := by
  have changed := ran.localUpdate
  cases value : p.later with
  | none =>
    rw [value] at changed
    exact (Option.some.inj changed).symm
  | some _ =>
    rw [value] at changed
    exact scope_here changed (ran.saved_variable ok)

theorem Executed.final_variable (ran : Executed p r) (ok : p.valid = true) :
    r.final.slot .variable p.localName = some (some (.value (p.later.getD p.localValue))) := by
  rw [ran.final_state,Store.patch_elsewhere _ (by decide : Region.variable ≠ Region.global),
    ran.returned_state ok]
  exact Store.patch_here _ _ _ _ _ (ran.saved_variable ok)

theorem Executed.final_parameter (ran : Executed p r) (ok : p.valid = true) (x : String) :
    r.final.slot .parameter x = r.ready.slot .parameter x := by
  have g : Region.parameter ≠ Region.global := by decide
  have v : Region.parameter ≠ Region.variable := by decide
  rw [ran.final_state,Store.patch_elsewhere _ g,ran.returned_state ok,Store.patch_elsewhere _ v,
      ran.saved_state ok,Store.put_elsewhere _ g,ran.local_state,Store.put_elsewhere _ v]

theorem Executed.saved_probe (ran : Executed p r) (ok : p.valid = true) :
    r.final.slot .global p.bodyProbe.destination = some (some (p.bodyProbe.cell variables)) := by
  have ne := (Program.reserves ok (Program.destinations ok).1).1
  rw [ran.final_state,Store.patch_distinct _ _ ne,ran.returned_state ok,
    Store.patch_elsewhere _ (by decide : Region.global ≠ Region.variable),
    ran.saved_state ok,Store.put_here]

theorem Executed.other_global (ran : Executed p r) (ok : p.valid = true)
    {x} (notBody : x ≠ p.bodyProbe.destination) :
    r.returned.slot .global x = r.ready.slot .global x := by
  have apart : Region.global ≠ Region.variable := by decide
  rw [ran.returned_state ok,Store.patch_elsewhere _ apart,ran.saved_state ok,
    Store.put_distinct _ _ notBody,ran.local_state,Store.put_elsewhere _ apart]
end JsProof.Test262.ParameterScope
