import Test262SpeciesCaptureRead

/-! The declaration sequence allocates the returned instance before
the constructor. The callback and the method arguments are evaluated
only after the receiver and constructor properties are initialized.
No assertion influences setup, dispatch or the resulting object. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesCaptures
open Objects

structure Plan where
  actor : ObjectId
  source : ObjectId
  code : Code
  operation : Operation
  callback : V

def Code.declarations (c : Code) : List SpeciesScripts.Statement :=
  match c.globals with
  | none => [.assign true c.args (.scalar (.constant .undef))]
  | some g =>
    [.assign true g.receiver (.scalar (.constant .undef)),
      .assign true c.args (.scalar (.constant .undef)),
      .assign true g.result (.scalar (.constant .undef)),
      .assign true g.count (.scalar (.constant (.whole false g.start))),
      .assign true g.existing (.array [] false)]

def Program.receiver (p : Program) : List SpeciesScripts.Statement :=
  [.assign true p.source (.array p.items false),
    .write (.name p.source) ArraySpecies.ctorKey (.record none),
    .write (.ctor p.source) ArraySpecies.speciesKey (.named p.fn)]

def callback (h : Realm) : Operation → V × Realm
  | .edit .. => (.undef,h)
  | .map | .filter =>
    let (cb,t) := SpeciesScripts.allocateFunction h 0 .empty
    (.object cb,t)

def prepare (p : Program) : Option (Plan × Realm) := do
  let a ← SpeciesScripts.execute SpeciesScripts.initial p.code.declarations
  let (actor,b) := closure a
  let d ← SpeciesScripts.bind true b p.fn (.object actor)
  let e ← SpeciesScripts.execute d p.receiver
  let source ← SpeciesScripts.objectNamed e p.source
  let (cb,h) := callback e p.operation
  guard ((SpeciesScripts.kind h actor).constructible)
  return (⟨actor,source,p.code,p.operation,cb⟩,h)

def Prepared (p : Program) (plan : Plan) (h : Realm) : Prop :=
  ∃ a d e source cb,
    SpeciesScripts.Sequence SpeciesScripts.initial p.code.declarations a ∧
    SpeciesScripts.bind true (closure a).2 p.fn (.object (closure a).1) = some d ∧
    SpeciesScripts.Sequence d p.receiver e ∧
    SpeciesScripts.objectNamed e p.source = some source ∧
    callback e p.operation = (cb,h) ∧
    SpeciesEdits.HasConstruct h (closure a).1 ∧
    plan = ⟨(closure a).1,source,p.code,p.operation,cb⟩

variable {p : Program} {plan : Plan} {h t : Realm} {out : Outcome State V}

theorem prepare_iff : prepare p = some (plan,h) ↔ Prepared p plan h := by
  constructor
  · intro ok
    obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,bound,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨e,next,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨source,seen,rest⟩ := Assign.bind_some_iff.mp rest
    cases init : callback e p.operation with
    | mk cb u =>
      dsimp only at rest
      rw [init] at rest
      obtain ⟨slot,eq⟩ := DescriptorScripts.guard_then.mp rest
      cases eq
      exact ⟨a,d,e,source,cb,SpeciesScripts.execute_iff.mp first,bound,
        SpeciesScripts.execute_iff.mp next,seen,init,SpeciesEdits.slot_iff.mp slot,rfl⟩
  · rintro ⟨a,d,e,source,cb,first,bound,next,seen,init,slot,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨_,SpeciesScripts.execute_iff.mpr first,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,bound,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,SpeciesScripts.execute_iff.mpr next,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,seen,?_⟩
    dsimp only
    rw [init]
    exact DescriptorScripts.guard_then.mpr ⟨SpeciesEdits.slot_iff.mpr slot,rfl⟩

def Plan.ops (plan : Plan) : ArrayCallback.Ops State :=
  {SpeciesScripts.ops with allocate := ArraySpecies.create (species plan.code plan.actor)}

def Plan.request (plan : Plan) (method : ArrayCallback.Method) : ArrayCallback.Request :=
  ⟨method,.object plan.source,plan.callback,none⟩

def Plan.run (plan : Plan) (h : Realm) : Option (Outcome State V) :=
  match plan.operation with
  | .map => ArrayCallback.invoke plan.ops h (plan.request .map) SpeciesScripts.budget
  | .filter => ArrayCallback.invoke plan.ops h (plan.request .filter) SpeciesScripts.budget
  | .edit method xs => do
    let (args,t) ← SpeciesEdits.arguments h xs
    SpeciesEdits.invoke (species plan.code plan.actor) t plan.source args method

def Traced (plan : Plan) (h : Realm) (m : ArrayCallback.Method) (out : Outcome State V) : Prop :=
  ∃ tr, ArrayCallback.Executes plan.ops h (plan.request m) tr ∧
    tr.events.length ≤ SpeciesScripts.budget ∧ (tr.result,tr.heap) = out

def Applied (plan : Plan) (h : Realm) (out : Outcome State V) : Prop :=
  match plan.operation with
  | .map => SpeciesScripts.Installed .map ∧ Traced plan h .map out
  | .filter => SpeciesScripts.Installed .filter ∧ Traced plan h .filter out
  | .edit method xs =>
    SpeciesEdits.Installed method ∧ ∃ args t, SpeciesEdits.Arguments h xs args t ∧
      SpeciesEdits.Executes (species plan.code plan.actor) t plan.source args method out

theorem run_iff : plan.run h = some out ↔ Applied plan h out := by
  rw [Plan.run,Applied]
  cases plan.operation with
  | map => exact ⟨fun ok => ⟨SpeciesScripts.installed .map,ArrayCallback.invoke_iff.mp ok⟩,
      fun ok => ArrayCallback.invoke_iff.mpr ok.2⟩
  | filter => exact ⟨fun ok => ⟨SpeciesScripts.installed .filter,ArrayCallback.invoke_iff.mp ok⟩,
      fun ok => ArrayCallback.invoke_iff.mpr ok.2⟩
  | edit m xs =>
    constructor
    · intro ok
      obtain ⟨⟨args,t⟩,seen,ran⟩ := Assign.bind_some_iff.mp ok
      exact ⟨SpeciesEdits.installed m,args,t,SpeciesEdits.arguments_iff.mp seen,
        SpeciesEdits.invoke_iff.mp ran⟩
    · rintro ⟨_,args,t,seen,ran⟩
      exact Assign.bind_some_iff.mpr ⟨_,SpeciesEdits.arguments_iff.mpr seen,
        SpeciesEdits.invoke_iff.mpr ran⟩

theorem Applied.unique {a b : Outcome State V} (left : Applied plan h a) (right : Applied plan h b) :
    a = b := Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

def output (p : Program) (h : Realm) (id : ObjectId) : Option Realm :=
  match p.code.globals with
  | none => some h
  | some names => SpeciesScripts.bind false h names.result (.object id)

def invoke (p : Program) : Option Realm := do
  let (plan,h) ← prepare p
  let (.normal (.object id),t) ← plan.run h | none
  output p t id

def Returns (p : Program) (t : Realm) : Prop :=
  ∃ plan h id u, Prepared p plan h ∧ Applied plan h (.normal (.object id),u) ∧
    output p u id = some t

theorem invoke_iff : invoke p = some t ↔ Returns p t := by
  constructor
  · intro ok
    obtain ⟨⟨plan,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | normal v =>
      cases v with
      | object id => exact ⟨_,_,_,_,prepare_iff.mp ready,run_iff.mp ran,rest⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨plan,h,id,u,ready,ran,bound⟩
    exact Assign.bind_some_iff.mpr ⟨_,prepare_iff.mpr ready,
      Assign.bind_some_iff.mpr ⟨_,run_iff.mpr ran,bound⟩⟩

theorem Returns.independent (ran : Returns p t) (claims : Claims) :
    Returns {p with claims := claims} t := ran

theorem Returns.unique (left : Returns p h) (right : Returns p t) : h = t :=
  Option.some.inj ((invoke_iff.mpr left).symm.trans (invoke_iff.mpr right))

end JsProof.Test262.SpeciesCaptures
