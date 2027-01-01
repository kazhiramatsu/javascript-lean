import FlowClassFreshConstruct

/-!
The public lookup used for nested constructor and extracted method
properties has no observable calls. Prove this from the abruptly failing
fallback rather than assuming an arbitrary accessor leaves the heap alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {enter : Handler} {s t : World} {id : ObjectId} {label : String} {v : V}

private theorem transparent_read {d : Option Descriptor} {h u : Store}
    (read : readDescriptor noCalls h (.object id) d = (.normal v,u)) :
    h = u ∧ ∀ f, readDescriptor f h (.object id) d = (.normal v,h) := by
  cases d with
  | none => cases read; exact ⟨rfl,fun _ => rfl⟩
  | some desc =>
    cases desc with
    | data => cases read; exact ⟨rfl,fun _ => rfl⟩
    | accessor getter =>
      cases getter with
      | none => cases read; exact ⟨rfl,fun _ => rfl⟩
      | some => cases read

theorem transparent_get {h u : Store} {k : Key} {fuel : Nat}
    (read : Objects.get noCalls h id k (.object id) fuel = some (.normal v,u)) :
    h = u ∧ ∀ f, Objects.Get f h id k (.object id) fuel (.normal v,h) := by
  rw [Objects.get] at read
  cases searched : search h id k fuel with
  | none => rw [searched] at read; cases read
  | some hit =>
    rw [searched,Option.map_some,Option.some.injEq] at read
    obtain ⟨same,all⟩ := transparent_read read
    refine ⟨same,fun f => Objects.get_iff.mpr ?_⟩
    rw [Objects.get,searched,Option.map_some,all f]

def member (id : ObjectId) (label : String) : Task V :=
  choose (nameKey label) fun key =>
    setup (Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
      Objects.get noCalls h id key (.object id) h.nodes.length) .done)

theorem member_iff :
    Runs (system enter) (member id label) s v t ↔ getValue s id label = some v ∧ s = t := by
  rw [member,choose_iff,getValue]
  constructor
  · rintro ⟨k,named,op⟩
    obtain ⟨h,ran,rfl⟩ := setup_iff.mp op
    obtain ⟨_,_,first,rest⟩ := Flow.ObjectEffect.normal_iff.mp ran
    cases rest
    have got : Objects.get noCalls s.heap id k (.object id) s.heap.nodes.length =
        some (.normal v,h) := Runs.action_iff.mp first
    obtain ⟨rfl,_⟩ := transparent_get got
    rw [named]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [got]
    exact ⟨rfl,rfl⟩
  · rintro ⟨read,rfl⟩
    obtain ⟨k,named,ok⟩ := splitBind read
    obtain ⟨⟨status,h⟩,got,ok⟩ := splitBind ok
    cases status with
    | normal x =>
      cases ok
      obtain ⟨rfl,_⟩ := transparent_get got
      exact ⟨k,named,setup_iff.mpr
        ⟨_,Flow.ObjectEffect.normal_iff.mpr ⟨_,_,Runs.action_iff.mpr got,.done⟩,rfl⟩⟩
    | _ => cases ok

theorem member_bind {β : Type} {k : V → Task β} {b : β} :
    Runs (system enter) ((member id label).bind k) s b t ↔
      ∃ v, getValue s id label = some v ∧ Runs (system enter) (k v) s b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨read,rfl⟩ := member_iff.mp first
    exact ⟨_,read,last⟩
  · rintro ⟨_,read,last⟩
    exact ⟨_,_,member_iff.mpr ⟨read,rfl⟩,last⟩

def resolve (target : String) : Option String → Task ClassInfo
  | none => fetch (fun w => w.classInfo target) .done
  | some label =>
    fetch (fun w => w.object target) fun id =>
    (member id label).bind fun
      | .object ctor => fetch (fun w => lookup ctor w.classes) .done
      | _ => .blocked "expected a nested constructor"

def constructorFor (w : World) (target : String) : Option String → Option ClassInfo
  | none => w.classInfo target
  | some label => do
    let id ← w.object target
    let .object ctor ← getValue w id label | none
    lookup ctor w.classes

theorem resolve_iff {target : String} {key : Option String} {info : ClassInfo} :
    Runs (system enter) (resolve target key) s info t ↔
      constructorFor s target key = some info ∧ s = t := by
  cases key with
  | none =>
    rw [resolve,fetch_iff]
    constructor
    · rintro ⟨_,found,last⟩; cases last; exact ⟨found,rfl⟩
    · rintro ⟨found,rfl⟩; exact ⟨_,found,.done⟩
  | some label =>
    rw [resolve,fetch_iff,constructorFor]
    constructor
    · rintro ⟨i,base,run⟩
      obtain ⟨v,read,last⟩ := member_bind.mp run
      cases v with
      | object ctor =>
        obtain ⟨_,found,done⟩ := fetch_iff.mp last
        cases done
        rw [base]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [read]
        exact ⟨found,rfl⟩
      | _ => cases last
    · rintro ⟨ok,rfl⟩
      obtain ⟨_,base,ok⟩ := splitBind ok
      obtain ⟨v,read,found⟩ := splitBind ok
      cases v with
      | object =>
        exact ⟨_,base,member_bind.mpr ⟨_,read,fetch_iff.mpr ⟨_,found,.done⟩⟩⟩
      | _ => cases found

end JsProof.Test262.Classes.FreshFlow
