import FlowClassFreshReference
import FlowClassEvents

/-! The base, an optional explicit receiver and the argument list may
    all allocate new objects. Each step sees the previous allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {enter : Handler} {s t : World} {v : V}

def instantiate (info : ClassInfo) : Task V :=
  (create info).bind fun id => .done (.object id)

theorem instantiate_iff (info : ClassInfo) :
    Implements (system enter) (instantiate info)
      (fun w => do let (id,next) ← Fresh.create w info; return (.object id,next)) :=
  then_iff (create_iff info) (g := fun id w => some (Objects.Value.object id,w))
    (fun _ => Implements.done _)

def fresh (target : String) (key : Option String) : Task V :=
  (resolve target key).bind instantiate

private theorem lookup_first (w : World) (target : String) (key : Option String) :
    Fresh.fresh w target key =
      (do let info ← constructorFor w target key
          let (id,next) ← Fresh.create w info
          return (.object id,next)) := by
  cases key with
  | none => rfl
  | some label =>
    rw [Fresh.fresh.eq_def,constructorFor]
    dsimp only
    cases w.object target with
    | none => rfl
    | some id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases getValue w id label with
      | none => rfl
      | some v => cases v <;> rfl

theorem fresh_iff (target : String) (key : Option String) :
    Implements (system enter) (fresh target key) (fun w => Fresh.fresh w target key) := by
  intro w out t
  dsimp only
  rw [fresh,Runs.bind_iff,lookup_first]
  constructor
  · rintro ⟨info,_,first,rest⟩
    obtain ⟨found,rfl⟩ := resolve_iff.mp first
    rw [found]
    exact (instantiate_iff _).mp rest
  · intro ok
    obtain ⟨info,found,done⟩ := splitBind ok
    exact ⟨_,_,resolve_iff.mpr ⟨found,rfl⟩,(instantiate_iff _).mpr done⟩

def recordWith (fields : List (Key × Descriptor)) : Task V :=
  .read fun w =>
    let (id,h) := w.heap.allocate {properties := fields}
    .write {w with heap := h} (.done (.object id))

def record : Option (String × Datum) → Task V
  | none => recordWith []
  | some (label,d) => choose (nameKey label) fun k =>
    recordWith [(k,.fresh (.primitive d))]

theorem record_iff (prop : Option (String × Datum)) :
    Implements (system enter) (record prop) (fun w => Fresh.record w prop) := by
  intro w out t
  dsimp only [Fresh.record]
  cases prop with
  | none =>
    rw [record,recordWith,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    exact ⟨fun ⟨rfl,rfl⟩ => rfl,fun ok => by cases ok; exact ⟨rfl,rfl⟩⟩
  | some pair =>
    obtain ⟨label,d⟩ := pair
    dsimp only [record]
    cases nameKey label with
    | none => exact Implements.blocked _
    | some k =>
      rw [choose,recordWith,Runs.read_iff,Runs.write_iff,Runs.done_iff]
      exact ⟨fun ⟨rfl,rfl⟩ => rfl,fun ok => by cases ok; exact ⟨rfl,rfl⟩⟩

def atom : Fresh.Atom → Task V
  | .ref name => fetch (fun w => lookup name w.locals) .done
  | .value d => .done (.primitive d)
  | .fresh target member => fresh target member
  | .record field => record field

theorem atom_iff (x : Fresh.Atom) :
    Implements (system enter) (atom x) (fun w => x.eval w) := by
  intro w out t
  cases x with
  | value => exact Implements.done _
  | ref key =>
    dsimp only [atom,fetch,Atom.eval]
    rw [Runs.read_iff]
    cases lookup key w.locals with
    | none => exact Implements.blocked _
    | some => exact Implements.done _
  | fresh => exact fresh_iff _ _
  | record => exact record_iff _

def object (x : Fresh.Atom) : Task ObjectId :=
  (atom x).bind fun
    | .object id => .done id
    | _ => .blocked "expected an object argument"

theorem object_iff {x : Fresh.Atom} {id : ObjectId} :
    Runs (system enter) (object x) s id t ↔ x.eval s = some (.object id,t) := by
  rw [object,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,first,last⟩
    cases v <;> cases last
    exact (atom_iff _).mp first
  · exact fun ok => ⟨_,_,(atom_iff _).mpr ok,.done⟩

def arguments (args : List Fresh.Atom) := Flow.Events.compile atom args

theorem arguments_iff (xs : List Fresh.Atom) :
    Implements (system enter) (arguments xs) (fun w => evalArgs w xs) := by
  induction xs with
  | nil => exact Implements.done _
  | cons x xs ih =>
    intro s vs t
    dsimp only
    rw [arguments,Flow.Events.cons,evalArgs]
    constructor
    · rintro ⟨v,u,tail,first,rest,rfl⟩
      have one : x.eval s = some (v,u) := (atom_iff _).mp first
      have more : evalArgs u xs = some (tail,t) := ih.mp rest
      rw [one]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [more]; rfl
    · intro ok
      obtain ⟨⟨_,_⟩,first,ok⟩ := splitBind ok
      obtain ⟨⟨_,_⟩,more,ok⟩ := splitBind ok
      cases ok
      exact ⟨_,_,_,(atom_iff _).mpr first,ih.mpr more,rfl⟩

def factory (f : Fresh.Factory) : Task V :=
  (evaluate none [] none ⟨f.items,none⟩).bind fun info =>
  if f.instantiate then instantiate info else .done (.object info.cls.ctor)

theorem factory_iff (f : Fresh.Factory) :
    Implements (system enter) (factory f) f.invoke := by
  intro s v t
  rw [factory,following (evaluate_iff _ _ _ _),Fresh.Factory.invoke]
  cases Fresh.evaluate s none [] none ⟨f.items,none⟩ with
  | none => exact ⟨False.elim,fun bad => by cases bad⟩
  | some pair =>
    obtain ⟨info,next⟩ := pair
    cases f.instantiate with
    | true => exact instantiate_iff info
    | false => exact Implements.done _

theorem separate_classes {f : Fresh.Factory} {v₁ v₂ : V} {mid : World}
    (classes : f.instantiate = false)
    (first : Runs (system enter) (factory f) s v₁ mid)
    (second : Runs (system enter) (factory f) mid v₂ t) : v₁ ≠ v₂ :=
  factory_twice classes ((factory_iff _).mp first) ((factory_iff _).mp second)

end JsProof.Test262.Classes.FreshFlow
