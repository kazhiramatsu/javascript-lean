import FlowHeritageSampling

/-!
Connect the individual stages to actual plan derivations. The parent
is captured before argument evaluation, but the constructor check and
the prototype read use the state after the arguments.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Heritage.Sampling

variable {s u t : World} {m : Module} {n id target loc nt : Nat} {args : List Val}
  {v : Val} {x : Reply} {parent : Option Nat}

def rejected (m : Module) (s : World) (nt : Nat) : Option Nat → Bool
  | none => true
  | some i =>
    match Construction.resolve m s.heap i nt with
    | some (.error .typeError) => true
    | _ => false

theorem rejection (bad : rejected m s nt parent = true) (args : List Val) :
    Runs (system m) (construct m nt args parent) s (.error .typeError) s := by
  cases parent with
  | none => exact .done
  | some i =>
    rw [rejected] at bad
    have result : Construction.resolve m s.heap i nt = some (.error .typeError) := by
      split at bad
      · assumption
      · cases bad
    rw [construct]
    apply Runs.aborted
    exact Construction.checked_iff.mpr ⟨result,rfl⟩

def build (m : Module) (nt : Nat) (args : List Val) (parent : Option Nat) : Op Val :=
  fun n s =>
    if rejected m s nt parent then (.error (some .typeError),s)
    else sample m (construct m nt args parent) n s

theorem build_models (m : Module) (nt : Nat) (args : List Val) (parent : Option Nat) :
    Models m (construct m nt args parent) (build m nt args parent) := by
  constructor
  · intro s n x t eq
    rw [build] at eq
    split at eq
    · next bad =>
        cases x <;> cases eq
        exact rejection bad args
    · exact (actual _ _).sound eq
  · intro s x t ran
    cases bad : rejected m s nt parent with
    | false =>
      obtain ⟨n,all⟩ := (actual _ _).complete ran
      exact ⟨n,fun k large => by rw [build,bad]; exact all k large⟩
    | true =>
      obtain ⟨rfl,rfl⟩ := ran.deterministic (rejection bad args)
      exact ⟨0,fun _ _ => by rw [build,bad]; rfl⟩

def bindThis (loc : Nat) (s : World) : Val → Result Unit
  | .object i =>
    match Module.entryAt s.heap.extra.cells loc with
    | some none => (.ok (),initialized s loc i)
    | some (some _) => (.error (some .referenceError),s)
    | none => (.error none,s)
  | _ => (.error none,s)

def elements (m : Module) (id n : Nat) (s : World) : Val → Result Unit
  | .object i =>
    let r := sample m (.send (.fields id i false)) n s
    (r.1.map (fun _ => ()),r.2)
  | _ => (.error none,s)

def init (m : Module) (id : Nat) (v : Val) : Op Val := fun n s =>
  let r := elements m id n s v
  (r.1.map (fun _ => v),r.2)

theorem init_models (m : Module) (id target : Nat) :
    Models m (initFields id target false) (init m id (.object target)) := by
  have done (v : Val) : Models m (Act.pure v) (fun _ s => (.ok v,s)) := by
    constructor
    · intro s n r t ok
      cases r <;> cases ok
      exact .done
    · intro s r t ran
      cases ran
      exact ⟨0,fun _ _ => rfl⟩
  unfold initFields
  refine Models.same ((actual m (.send (.fields id target false))).bind
    (q := fun _ => Act.pure (Objects.Value.object target))
    (next := fun _ _ s => (.ok (Objects.Value.object target),s)) (fun _ => done (.object target))) ?_
  intro n s
  rw [init,elements,seq]
  cases sample m (.send (.fields id target false)) n s with
  | mk r t => cases r <;> rfl

def bind (m : Module) (id loc : Nat) (v : Val) : Op Val := fun n s =>
  match bindThis loc s v with
  | (.error e,t) => (.error e,t)
  | (.ok (),t) => init m id v n t

theorem binding_models (m : Module) (id loc : Nat) (v : Val) :
    Models m (bindReceiver id loc v) (bind m id loc v) := by
  constructor
  · intro s n r t ok
    cases v with
    | object target =>
      rw [bind,bindThis] at ok
      rw [bindReceiver,Runs.read_iff]
      cases present : Module.entryAt s.heap.extra.cells loc with
      | none => rw [present] at ok; cases r <;> cases ok
      | some cell =>
        rw [present] at ok
        cases cell with
        | none => exact .write ((init_models m id target).sound (n := n)
            (s := initialized s loc target) ok)
        | some old => cases r <;> cases ok; exact .done
    | _ => cases r <;> cases ok
  · intro s r t ran
    cases v with
    | object target =>
      rw [bindReceiver,Runs.read_iff] at ran
      cases present : Module.entryAt s.heap.extra.cells loc with
      | none => rw [present] at ran; cases ran
      | some cell =>
        rw [present] at ran
        cases cell with
        | none =>
          obtain ⟨n,all⟩ := (init_models m id target).complete
            (s := initialized s loc target) (Runs.write_iff.mp ran)
          exact ⟨n,fun k large => by rw [bind,bindThis,present]; exact all k large⟩
        | some old =>
          obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ran
          exact ⟨0,fun _ _ => by rw [bind,bindThis,present]; rfl⟩
    | _ => cases ran

end JsProof.Flow.Heritage.Sampling
