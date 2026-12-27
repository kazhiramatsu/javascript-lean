import Test262SpeciesPropertyCtor

/-! Install the chosen species as an own data property of the source's
fresh constructor holder. The early and inline function forms allocate
in source order. No postcondition occurs in this setup or the method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProperties
open Objects

structure Plan where
  ctor : Constructor
  actor : ObjectId
  source : ObjectId
  operation : Operation
  callback : Option V

def early (h : Realm) : Option String → Option (Option ObjectId × Realm)
  | none => some (none,h)
  | some id => do
    let (fn,t) := closure h 1
    return (some fn,← SpeciesScripts.bind true t id (.object fn))

def prepareCallback (h : Realm) : Operation → Option V × Realm
  | .flat => (none,h)
  | .map _ =>
    let (id,t) := closure h 0
    (some (.object id),t)
  | .filter =>
    let (id,t) := SpeciesScripts.allocateFunction h 0 .pass
    (some (.object id),t)
  | .flatMap =>
    let (id,t) := SpeciesScripts.allocateFunction h 1 .identity
    (some (.object id),t)

def prepare (globalName : Option String) (ctor : Constructor) (source : String)
    (items : List Scalar) (nested : Bool) (op : Operation) : Option (Plan × Realm) := do
  let (prior,a) ← early SpeciesScripts.initial globalName
  let (.object array,b) ← SpeciesScripts.literal a items nested | none
  let c ← SpeciesScripts.bind true b source (.object array)
  let d ← SpeciesScripts.write c (.name source) ArraySpecies.ctorKey (.record none)
  let holder ← SpeciesScripts.Reference.resolve d (.ctor source)
  let (id,e) := match prior with
    | none => closure d 1
    | some fn => (fn,d)
  let f ← SpeciesScripts.own e holder ArraySpecies.speciesKey (.object id)
  let (cb,h) := prepareCallback f op
  return (⟨ctor,id,array,op,cb⟩,h)

def Program.prepare (p : Program) :=
  SpeciesProperties.prepare p.global p.ctor p.source p.items p.nested p.op

theorem independent (p : Program) (expected : Property) :
    ({p with expected := expected} : Program).prepare = p.prepare := rfl

def Plan.species (p : Plan) : ArraySpecies.Ops State :=
  { SpeciesScripts.species with
    kind := fun h id => if id = p.actor then .constructor else SpeciesScripts.kind h id
    construct := fun h id len => if id = p.actor then construct p.ctor h id len else none }

def Plan.callable (p : Plan) (h : Realm) (f : V) : Bool :=
  match p.operation with
  | .map _ => decide (p.callback = some f)
  | _ => SpeciesScripts.callable h f

def Plan.invoke (p : Plan) (h : Realm) (call : ArrayCallback.Invocation) : Option (Outcome State V) := do
  match p.operation with
  | .map n =>
    guard (decide (p.callback = some call.callback))
    let .object id := call.callback | none
    return (.normal (SpeciesScripts.index n),SpeciesScripts.note h id call.thisArg call.args)
  | _ => SpeciesScripts.callback h call

def Plan.ops (p : Plan) : ArrayCallback.Ops State :=
  {SpeciesScripts.ops with
    callable := p.callable, invoke := p.invoke, allocate := ArraySpecies.create p.species}

theorem allocates {p : Plan} {h : Realm} {size : Nat} {out : Outcome State ObjectId} :
    p.ops.allocate h p.source size = some out ↔ ArraySpecies.Creates p.species h p.source size out :=
  ArraySpecies.create_iff

theorem reaches_constructor {p : Plan} {h t u v : Realm} {holder size : Nat}
    {out : Outcome State ObjectId}
    (isArray : SpeciesScripts.isArray h p.source = some (.normal true,t))
    (ctor : SpeciesScripts.get t p.source ArraySpecies.ctorKey = some (.normal (.object holder),u))
    (consult : ArraySpecies.skip p.species u holder = false)
    (actor : SpeciesScripts.get u holder ArraySpecies.speciesKey = some (.normal (.object p.actor),v)) :
    p.ops.allocate h p.source size = some out ↔ Constructs p.ctor v p.actor size out := by
  change ArraySpecies.create p.species h p.source size = some out ↔ _
  rw [ArraySpecies.selected (ops := p.species) isArray ctor]
  have good : (p.species.kind v p.actor).constructible = true := by
    change (if p.actor = p.actor then ArraySpecies.Kind.constructor else _).constructible = true
    rw [ite_eq_left rfl]
    rfl
  rw [ArraySpecies.custom_species consult actor good]
  change (if p.actor = p.actor then construct p.ctor v p.actor size else none) = some out ↔ _
  rw [ite_eq_left rfl,construct_iff]

end JsProof.Test262.SpeciesProperties
