import Test262BoundSurfaceAction

/-! The checker preserves the chronological order of mutations and
observations. No unsupported read can be used as a successful
assertion, including a missing rule in assert.throws. Only successful
assignment and actual throws are accepted in this two-mode fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundSurface
open Objects
open Values (Text)

def save (h : Store) (x : String) (v : V) :=
  { h with extra := {h.extra with bindings := (x,v) :: h.extra.bindings}}

def step (h : Store) : Event → Option Store
  | .assign site k d => put h site.id (.string k) (.primitive d)
  | .define site k fields => do
    let (.normal (.object i),t) ← define h site k fields | none
    guard (i == site.id)
    return t
  | .save x q => do return save h x (← query h q)
  | .compare a b => do
    let x ← query h a
    let y ← query h b
    guard (Test262.Properties.same x y)
    return h
  | .denied k op => denied h k op

def Acts (h : Store) (e : Event) (t : Store) : Prop :=
  match e with
  | .assign site k d =>
    Objects.Set invoke h site.id (.string k) (.primitive d) (.object site.id)
      h.nodes.length (.normal true,t)
  | .define site k fields => define h site k fields = some (.normal (.object site.id),t)
  | .save x q => ∃ v, query h q = some v ∧ t = save h x v
  | .compare a b => t = h ∧ ∃ v, query h a = some v ∧ query h b = some v
  | .denied k op => Denied h k op t

theorem definition_iff {h t : Store} {s : Site} {k : Text} {fields : List Cell} :
    step h (.define s k fields) = some t ↔
      define h s k fields = some (.normal (.object s.id),t) := by
  rw [step]
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,applied,last⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal v =>
      cases v with
      | object id =>
        obtain ⟨eq,done⟩ := DescriptorScripts.guard_then.mp last
        have same : id = s.id := Nat.eq_of_beq_eq_true eq
        cases done
        rw [same] at applied
        exact applied
      | _ => cases last
    | _ => cases last
  · intro ok
    rw [ok]
    exact DescriptorScripts.guard_then.mpr ⟨Nat.beq_refl _,rfl⟩

theorem definition_changes {h t : Store} {s : Site} {k : Text} {fields : List Cell}
    (step : Acts h (.define s k fields) t) :
    let (id,u) := literal h fields
    ∃ d v before after, Objects.Properties.toDescriptor hooks u u.nodes.length (.object id) =
        some (.normal d,v) ∧ d.valid = true ∧ v.node s.id = some before ∧
      Objects.Properties.Applied before (.string k) d after ∧ t.node s.id = some after ∧
      t = v.setNode s.id after := by
  dsimp only [Acts,define] at step
  exact Objects.Properties.successful_definition step

theorem step_iff {h t : Store} {e : Event} :
    step h e = some t ↔ Acts h e t := by
  cases e with
  | assign => exact put_iff
  | define => exact definition_iff
  | denied => exact denied_iff
  | save x q =>
    rw [step,Acts]
    constructor
    · intro ok
      obtain ⟨v,read,done⟩ := Assign.bind_some_iff.mp ok
      exact ⟨_,read,(Option.some.inj done).symm⟩
    · rintro ⟨v,read,rfl⟩
      rw [read];rfl
  | compare a b =>
    rw [step,Acts]
    constructor
    · intro ok
      obtain ⟨v,l,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨w,r,more⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨same,done⟩ := DescriptorScripts.guard_then.mp more
      cases (Test262.Properties.same_iff v w).mp same
      cases done
      exact ⟨rfl,_,l,r⟩
    · rintro ⟨rfl,v,l,r⟩
      rw [l,r]
      exact DescriptorScripts.guard_then.mpr ⟨(Test262.Properties.same_iff v v).mpr rfl,rfl⟩

def run (h : Store) : List Event → Option Store
  | [] => some h
  | e :: rest => do run (← step h e) rest

inductive Sequence : Store → List Event → Store → Prop where
  | done : Sequence h [] h
  | next : Acts h e u → Sequence u rest t → Sequence h (e :: rest) t

theorem run_iff {h t : Store} {events : List Event} :
    run h events = some t ↔ Sequence h events t := by
  induction events generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro done;cases done;rfl
  | cons e rest ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,first,tail⟩
      exact .next (step_iff.mp first) (ih.mp tail)
    · intro done
      cases done with
      | next first tail => exact ⟨_,step_iff.mpr first,ih.mpr tail⟩

def observes : Event → Bool
  | .compare .. | .denied .. => true
  | _ => false

def check (p : Program) :=
  p.events.any observes && ((create p.decl).bind fun h => run h p.events).isSome

def Verified (p : Program) :=
  p.events.any observes = true ∧ ∃ h t, create p.decl = some h ∧
    h.node wrapper = some (fieldsFree p.decl) ∧ h.extra.captured = some (bound p.decl) ∧
    callable h wrapper = true ∧ Sequence h p.events t

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨obs,yes⟩
    cases created : create p.decl with
    | none => rw [created] at yes;cases yes
    | some h =>
      rw [created] at yes
      change (run h p.events).isSome = true at yes
      cases ran : run h p.events with
      | none => rw [ran] at yes;cases yes
      | some t =>
        obtain ⟨slot,captured,callable⟩ := new_bound created
        exact ⟨obs,h,t,created,slot,captured,callable,run_iff.mp ran⟩
  · rintro ⟨obs,h,t,created,_,_,_,ran⟩
    rw [created]
    exact ⟨obs,by change (run h p.events).isSome = true;rw [run_iff.mpr ran];rfl⟩

end JsProof.Test262.BoundSurface
