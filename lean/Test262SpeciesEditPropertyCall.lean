import Test262SpeciesEditPropertyRead

/-! The species constructor is installed in source order. Invocation
evaluates the arguments before the array algorithm captures the length
or asks the constructor for an output. The descriptor expectation can
influence only the final verifyProperty call. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEditProperties
open Objects

structure Plan where
  ctor : Constructor
  actor : ObjectId
  source : ObjectId
  method : SpeciesEdits.Method
  args : List SpeciesScripts.Initializer

def Program.prepare (p : Program) : Option (Plan × Realm) := do
  let (prior,a) ← SpeciesProperties.early SpeciesScripts.initial p.global
  let (.object source,b) ← SpeciesScripts.literal a p.items p.nested | none
  let c ← SpeciesScripts.bind true b p.source (.object source)
  let d ← SpeciesScripts.write c (.name p.source) ArraySpecies.ctorKey (.record none)
  let holder ← SpeciesScripts.Reference.resolve d (.ctor p.source)
  let (actor,e) := match prior with
    | none => SpeciesProperties.closure d 1
    | some fn => (fn,d)
  let f ← SpeciesScripts.own e holder ArraySpecies.speciesKey (.object actor)
  return (⟨p.ctor,actor,source,p.method,p.arguments⟩,f)

def ops (c : Constructor) (actor : ObjectId) : ArraySpecies.Ops State :=
  { SpeciesScripts.species with
    kind := fun h id => if id = actor then .constructor else SpeciesScripts.kind h id
    construct := fun h id len => if id = actor then SpeciesProperties.construct c h id len else none }

theorem common_dispatch (p : SpeciesProperties.Plan) : ops p.ctor p.actor = p.species := rfl

theorem call_constructor {h : Realm} {actor size : Nat} {out : Outcome State ObjectId}
    {c : Constructor} :
    ArraySpecies.finish (ops c actor) h size (.object actor) = some out ↔
      SpeciesProperties.Constructs c h actor size out := by
  have yes : ((ops c actor).kind h actor).constructible = true := by
    change (if actor = actor then ArraySpecies.Kind.constructor else _).constructible = true
    rw [ite_eq_left rfl]
    rfl
  rw [ArraySpecies.finish,ite_eq_left yes]
  change (if actor = actor then SpeciesProperties.construct c h actor size else none) = some out ↔ _
  rw [ite_eq_left rfl,SpeciesProperties.construct_iff]

def Plan.run (p : Plan) (h : Realm) : Option (Outcome State V) := do
  let (args,t) ← SpeciesEdits.arguments h p.args
  SpeciesEdits.invoke (ops p.ctor p.actor) t p.source args p.method

def Applied (p : Plan) (h : Realm) (out : Outcome State V) : Prop :=
  SpeciesEdits.Installed p.method ∧ ∃ args t, SpeciesEdits.Arguments h p.args args t ∧
    SpeciesEdits.Executes (ops p.ctor p.actor) t p.source args p.method out

variable {p : Plan} {h : Realm} {out : Outcome State V}

theorem run_iff : p.run h = some out ↔ Applied p h out := by
  constructor
  · intro ok
    obtain ⟨⟨args,t⟩,evaluated,ran⟩ := Assign.bind_some_iff.mp ok
    exact ⟨SpeciesEdits.installed _,args,t,SpeciesEdits.arguments_iff.mp evaluated,
      SpeciesEdits.invoke_iff.mp ran⟩
  · rintro ⟨_,args,t,ready,ran⟩
    exact Assign.bind_some_iff.mpr ⟨_,SpeciesEdits.arguments_iff.mpr ready,
      SpeciesEdits.invoke_iff.mpr ran⟩

theorem Applied.unique {a b : Outcome State V} (one : Applied p h a) (two : Applied p h b) : a = b :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

def result (prog : Program) : Option Realm := do
  let (plan,h) ← prog.prepare
  let (.normal (.object id),t) ← plan.run h | none
  SpeciesScripts.bind true t prog.result (.object id)

def run (prog : Program) : Option Store :=
  (result prog).bind fun ready => SpeciesProperties.verify ready prog.result prog.expected

def check (prog : Program) : Bool := valid prog && (run prog).isSome

theorem independent_result (p : Program) (expected : Property) :
    result {p with expected := expected} = result p := rfl

end JsProof.Test262.SpeciesEditProperties
