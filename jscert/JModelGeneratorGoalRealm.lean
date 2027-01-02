import JModelAsyncConstructor
import Test262GeneratorGoal

/-!
Discover each constructor in its family-specific prototype graph.
The optional intrinsic helper reads the bound name, probes the actual
newTarget and performs construction on the heap returned by the probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.DynamicGoal
open Test262 GeneratorGoal Flow.Linear AsyncMachine
open GeneratorMeta (World key generatorCtor functionCtor Helpers)
open Objects (ObjectId)

def find (k : Family) (parent : Bool) : Code World ObjectId :=
  (emit (literal k)).bind fun id =>
    .read fun h =>
    fetch (if parent then h.parent id else some (.object id)) fun
      | .object obj =>
        fetch (h.data obj (key "constructor")) fun
        | .object ctor => insist (h.role ctor).callable (.done ctor)
        | _ => .blocked "missing constructor"
      | _ => .blocked "missing prototype"

theorem found (k : Family) (helper : Helpers) (parent : Bool) :
    effect (find k parent) (initial k helper) = discover k helper parent := by
  rw [find,sequence,emit_effect,Option.bind_eq_bind,Option.bind_some,effect,Flow.Linear.lookup,discover]
  generalize literal k (initial k helper) = pair
  obtain ⟨id,h⟩ := pair
  dsimp only
  cases parent
  · rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true)]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases h.data id (key "constructor") with
    | none => rfl
    | some ctor =>
      cases ctor with
      | object c =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases (h.role c).callable <;> rfl
      | _ => rfl
  rw [ite_eq_left rfl,ite_eq_left rfl]
  cases h.parent id with
  | none => rfl
  | some value =>
    cases value with
    | object obj =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases h.data obj (key "constructor") with
      | none => rfl
      | some ctor =>
        cases ctor with
        | object c =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          cases (h.role c).callable <;> rfl
        | _ => rfl
    | _ => rfl

def select (k : Family) : Code World ObjectId :=
  match k with
  | .ordinary => .done functionCtor
  | _ => find k false

theorem selected {k : Family} {h : World} {id : ObjectId} :
    Ends (select k) (initial k .plain) id h ↔ target k = some (id,h) := by
  rw [relation,runs_iff]
  cases k with
  | ordinary => exact Iff.rfl
  | _ => unfold select; dsimp only; rw [found]; exact Iff.rfl

def seed (helper : Bool) := initial .generator (if helper then .ctor else .plain)

def load (helper : Bool) : Code World Unit :=
  (find .generator (!helper)).bind fun id =>
    AsyncMachine.modify fun h => h.bind generatorName (.object id)

theorem loaded {helper : Bool} {h : World} :
    Ends (load helper) (seed helper) () h ↔ GeneratorGoal.bind helper = some h := by
  rw [load,AsyncMachine.bind,GeneratorGoal.bind,seed]
  constructor
  · rintro ⟨id,t,lookup,write⟩
    rw [relation,runs_iff,found] at lookup
    exact GeneratorMeta.repack lookup (modify_iff.mp write)
  · intro ok
    obtain ⟨⟨id,t⟩,step,write⟩ := GeneratorMeta.unpack ok
    exact ⟨id,t,relation.mpr (runs_iff.mpr (by rw [found]; exact step)),modify_iff.mpr write⟩

def probe : Code World ObjectId :=
  (load true).bind fun _ =>
    AsyncConstructor.build some generatorName construct

theorem constructor :
    (∃ id h, Ends probe (seed true) id h ∧ AsyncIntrinsic.Result h id) ↔ Constructor := by
  constructor
  · rintro ⟨id,t,run,result⟩
    obtain ⟨⟨⟩,h,setup,body⟩ := AsyncMachine.bind.mp run
    obtain ⟨_,u,start,observed,built⟩ := AsyncConstructor.build_iff.mp body
    cases start
    obtain ⟨_,same,name,_⟩ := ready true
    cases Option.some.inj (same.symm.trans (loaded.mp setup))
    exact ⟨_,u,id,t,same,name,observed,built,result⟩
  · rintro ⟨h,u,id,t,setup,_,observed,built,result⟩
    exact ⟨id,t,AsyncMachine.bind.mpr ⟨(),h,loaded.mpr setup,
      AsyncConstructor.build_iff.mpr ⟨h,u,rfl,observed,built⟩⟩,result⟩

end JsProof.JSCert.Registered.DynamicGoal
