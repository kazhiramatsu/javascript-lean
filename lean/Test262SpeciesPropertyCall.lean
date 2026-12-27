import Test262SpeciesPropertySetup

/-! The species hook is replaced for this constructor profile only.
The callback traces, slot definition, traversal budget and depth-one
mapper are shared with the ordinary array profiles. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProperties
open Objects

def flattenWith (ops : ArrayCallback.Ops State) (h : Realm) (id : ObjectId) (cb : Option V) :
    Option (Outcome State V) :=
  (SpeciesScripts.measure h id).bind fun measured =>
    Outcome.bind measured fun len t =>
      if cb.any (fun f => !SpeciesScripts.callable t f) then some (.typeError,t) else
        (ops.allocate t id 0).bind fun created =>
          Outcome.bind created fun dest u =>
            (SpeciesScripts.bounded (SpeciesScripts.mapper id dest cb) id u 0 len).map
              (Outcome.map fun _ => Value.object dest)

theorem old_flatten (h : Realm) (i : ObjectId) (f : Option V) :
    flattenWith SpeciesScripts.ops h i f = SpeciesScripts.flatten h i f := rfl

def Flattens (p : Plan) (h : Realm) (out : Outcome State V) : Prop :=
  SpeciesScripts.After (fun seen => SpeciesScripts.measure h p.source = some seen)
    (fun len t result =>
      if p.callback.any (fun f => !SpeciesScripts.callable t f)
      then (Objects.Completion.typeError,t) = result
      else SpeciesScripts.After (ArraySpecies.Creates p.species t p.source 0)
        (SpeciesScripts.Fills p.source p.callback len) result) out

variable {h t : Realm} {p : Plan} {out : Outcome State V}

theorem flatten_iff :
    flattenWith p.ops h p.source p.callback = some out ↔ Flattens p h out := by
  rw [flattenWith,Flattens]
  apply SpeciesScripts.after_iff (fun _ => Iff.rfl)
  intro len a
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · apply SpeciesScripts.after_iff (fun _ => allocates)
    intro dest b
    constructor
    · intro ok
      obtain ⟨r,done,eq⟩ := Assign.map_some ok
      exact ⟨r,done,eq⟩
    · rintro ⟨r,done,rfl⟩
      rw [done]
      rfl

def Plan.request (p : Plan) (m : ArrayCallback.Method) : ArrayCallback.Request :=
  ⟨m,.object p.source,p.callback.getD .undef,none⟩

def Plan.run (p : Plan) (h : Realm) : Option (Outcome State V) :=
  match p.operation with
  | .map _ => ArrayCallback.invoke p.ops h (p.request .map) SpeciesScripts.budget
  | .filter => ArrayCallback.invoke p.ops h (p.request .filter) SpeciesScripts.budget
  | .flat | .flatMap => flattenWith p.ops h p.source p.callback

def Traced (p : Plan) (h : Realm) (m : ArrayCallback.Method) (out : Outcome State V) : Prop :=
  ∃ tr, ArrayCallback.Executes p.ops h (p.request m) tr ∧ tr.events.length ≤ SpeciesScripts.budget ∧
    (tr.result,tr.heap) = out

def Applied (p : Plan) (h : Realm) (out : Outcome State V) : Prop :=
  SpeciesScripts.Installed p.operation.method ∧
    match p.operation with
    | .map _ => Traced p h .map out
    | .filter => Traced p h .filter out
    | .flat | .flatMap => Flattens p h out

theorem run_iff : p.run h = some out ↔ Applied p h out := by
  rw [Plan.run,Applied]
  have installed := SpeciesScripts.installed p.operation.method
  rw [and_iff_right installed]
  cases p.operation with
  | map | filter => exact ArrayCallback.invoke_iff
  | flat | flatMap => exact flatten_iff

theorem Applied.unique {a b : Outcome State V} (one : Applied p h a) (two : Applied p h b) : a = b :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

def result (prog : Program) : Option Realm := do
  let (plan,h) ← prog.prepare
  let (.normal (.object id),t) ← plan.run h | none
  SpeciesScripts.bind true t prog.result (.object id)

def run (prog : Program) : Option Store :=
  (result prog).bind fun ready => verify ready prog.result prog.expected

def check (prog : Program) : Bool := valid prog && (run prog).isSome

theorem independent_result (p : Program) (expected : Property) :
    result {p with expected := expected} = result p := rfl

end JsProof.Test262.SpeciesProperties
