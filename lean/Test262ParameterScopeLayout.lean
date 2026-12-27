import Test262ParameterScope

/-!
The captured probes are held in outer bindings. Neither a formal nor a
body variable can shadow a declared probe destination. Body and outer
updates therefore affect disjoint records even when their names coincide.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

variable {p : Program} {r : Report} {s next : Store} {x : String}

theorem Program.reserves (ok : p.valid = true) (dest : x ∈ p.probes) :
    x ≠ p.outer ∧ x ≠ p.formal ∧ x ≠ p.localName := by
  have ordered := (Program.distinct ok).1
  change (p.outer :: (p.probes ++ p.target.names)).Nodup at ordered
  have mem : x ∈ p.probes ++ p.target.names := List.mem_append_left _ dest
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have names := ok.1.1.1
  rw [Program.wellScoped,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at names
  have fresh {y} (privateName : p.privateName y = true) : x ≠ y := by
    intro same
    cases same
    rw [Program.privateName,Defaults.Read.present_iff.mpr mem] at privateName
    cases privateName
  cases ordered with
  | cons apart _ => exact ⟨(apart x mem).symm,fresh names.1.1.2,fresh names.1.2⟩

theorem Program.destinations (ok : p.valid = true) :
    p.bodyProbe.destination ∈ p.probes ∧
    ∀ c, p.initial = .probe c → c.destination ∈ p.probes := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have names := ok.1.1.1
  simp only [Program.wellScoped,Program.saves,Bool.and_eq_true] at names
  refine ⟨Defaults.Read.present_iff.mp names.2.1,?_⟩
  intro c init
  have good := names.2.2
  rw [init] at good
  exact Defaults.Read.present_iff.mp good

theorem scope_here {reg : Region} {v cell parents}
    (write : s.assign x (reg :: parents) v = some next)
    (present : s.slot reg x = some cell) : next = s.put reg x (some v) := by
  obtain ⟨q,_,path,_,rfl⟩ := assigned write
  cases path with
  | here => rfl
  | parent missing => rw [present] at missing; cases missing

theorem global_write {v} (write : s.assign x globals v = some next) :
    next = s.put .global x (some v) := by
  obtain ⟨q,_,path,_,rfl⟩ := assigned write
  cases path with
  | here => rfl
  | parent _ further => cases further

theorem initial_write {c : Capture} (save : c.save p.base parameters = some next) :
    next = p.base.put .global c.destination (some (c.cell parameters)) := by
  obtain ⟨q,old,path,stored,rfl⟩ := assigned save
  cases path with
  | here =>
    change Defaults.lookup c.destination [(p.formal,none)] = some (some old) at stored
    rw [Defaults.lookup] at stored
    split at stored
    · cases stored
    · cases stored
  | parent _ further =>
    cases further with
    | here => rfl
    | parent _ more => cases more

theorem Evaluated.private_frames {actual init v}
    (ran : Evaluated p.base actual init v s) : s.parameter = [(p.formal,none)] ∧ s.vars = [] := by
  cases ran with
  | supplied | literal => exact ⟨rfl,rfl⟩
  | probe saved => rw [initial_write saved]; exact ⟨rfl,rfl⟩

theorem Prepared.frames (start : Prepared p s) :
    (∃ cell, s.slot .variable p.localName = some cell) ∧
    (∀ name, name ≠ p.localName → s.slot .variable name = none) ∧
    (∀ name, name ≠ p.formal → s.slot .parameter name = none) := by
  obtain ⟨_,_,state,_,_,initial,rfl⟩ := start
  obtain ⟨params,vars⟩ := initial.private_frames
  unfold Program.enter
  refine ⟨⟨_,Store.put_here ..⟩,?_,?_⟩
  · intro name ne
    rw [Store.put_distinct _ _ ne,
        Store.put_elsewhere _ (by decide : Region.variable ≠ Region.parameter)]
    change Defaults.lookup name state.vars = none
    rw [vars]; rfl
  · intro name ne
    rw [Store.put_elsewhere _ (by decide : Region.parameter ≠ Region.variable),
        Store.put_distinct _ _ ne]
    change Defaults.lookup name state.parameter = none
    rw [params,Defaults.lookup,ite_eq_right ne]
    rfl

theorem Executed.local_state (ran : Executed p r) :
    r.localState = r.ready.put .variable p.localName (some (.value p.localValue)) := by
  obtain ⟨_,present⟩ := ran.setup.frames.1
  exact scope_here ran.localWrite present

theorem Executed.saved_state (ran : Executed p r) (ok : p.valid = true) :
    r.saved = r.localState.put .global p.bodyProbe.destination
      (some (p.bodyProbe.cell variables)) := by
  obtain ⟨_,formal,localName⟩ := Program.reserves ok (Program.destinations ok).1
  have noVar : r.localState.slot .variable p.bodyProbe.destination = none := by
    rw [ran.local_state,Store.put_distinct _ _ localName]
    exact ran.setup.frames.2.1 _ localName
  have noParam : r.localState.slot .parameter p.bodyProbe.destination = none := by
    rw [ran.local_state,Store.put_elsewhere _ (by decide : Region.parameter ≠ Region.variable)]
    exact ran.setup.frames.2.2 _ formal
  obtain ⟨q,_,path,_,same⟩ := assigned ran.capture
  have isGlobal : q = .global := by
    cases path with
    | here hit => rw [noVar] at hit; cases hit
    | parent _ param =>
      cases param with
      | here hit => rw [noParam] at hit; cases hit
      | parent _ global =>
        cases global with
        | here => rfl
        | parent _ more => cases more
  rw [isGlobal] at same
  exact same
end JsProof.Test262.ParameterScope
