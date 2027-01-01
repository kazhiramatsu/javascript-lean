import FlowClassReturnEnter
import FlowClassReturnSteps
import Test262ClassReturnConstruct

/-! Resolve the class first. A missing name is a ReferenceError only when
    absent from both the script realm and the local class registry. Consult
    the final receiver only after the constructor body has completed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def resolve (d : Definition) (name : String) : Task Derived.Answer :=
  if name = d.name then
    match d.constructor with
    | none => .blocked "no explicit derived constructor"
    | some c =>
      (enter c).bind fun _ =>
      (body d c.steps).bind fun result =>
      .read fun s => .done (finish s.self result)
  else .read fun s =>
    if Realm.scriptNames.contains name = false ∧ lookup name s.env.h.extra.classes = none then
      .done (.exception (.absent name))
    else .blocked "unmodeled construction target"

variable {d : Definition} {s t : State}

theorem resolve_iff {name a} :
    Runs machine (resolve d name) s a t ↔ Constructed d s name a t := by
  rw [resolve]
  constructor
  · intro ran
    split at ran
    · rename_i same
      split at ran
      · cases ran
      · rename_i code present
        obtain ⟨⟨⟩,_,init,ran⟩ := Runs.bind_iff.mp ran
        obtain ⟨_,_,result,ran⟩ := Runs.bind_iff.mp ran
        rw [Runs.read_iff] at ran
        cases ran
        exact .body same present (enter_iff.mp init) (reaches_iff.mp result)
    · rename_i diff
      rw [Runs.read_iff] at ran
      split at ran
      · rename_i missing
        cases ran
        exact .absent diff missing.1 missing.2
      · cases ran
  · intro ok
    cases ok with
    | absent diff h empty =>
      rw [ite_eq_right diff,Runs.read_iff,ite_eq_left (And.intro h empty)]
      exact .done
    | body same present init result =>
      rw [ite_eq_left same,present]
      exact Runs.bind_iff.mpr ⟨(),_,enter_iff.mpr init,
        Runs.bind_iff.mpr ⟨_,_,reaches_iff.mpr result,.read .done⟩⟩

def start (d : Definition) : Derived.Start → Task Unit
  | .skip => .done ()
  | .discard =>
    (resolve d d.name).bind fun
      | .object _ => .done ()
      | _ => .blocked "uncaught construction exception"
  | .assign dest =>
    (resolve d d.name).bind fun
      | .object id => update (fun s => s.write dest (.value (.object id)))
      | _ => .blocked "construction failed before assignment"
  | .expect expected name =>
    (resolve d name).bind fun
      | .exception why => expect why expected
      | _ => .blocked "expected a construction error"

theorem start_iff {cmd} :
    Runs machine (start d cmd) s () t ↔ Started d s cmd t := by
  constructor
  · intro run
    cases cmd with
    | skip => cases run; exact .skip
    | discard =>
      obtain ⟨_|_,_,create,last⟩ := Runs.bind_iff.mp run
      · cases last; exact .discard (resolve_iff.mp create)
      · cases last
    | assign dest =>
      obtain ⟨_|_,_,create,last⟩ := Runs.bind_iff.mp run
      · cases update_iff.mp last
        exact .assign (resolve_iff.mp create)
      · cases last
    | expect expected name =>
      obtain ⟨_|_,_,create,last⟩ := Runs.bind_iff.mp run
      · cases last
      · obtain ⟨kind,rfl⟩ := State.matched (expect_iff.mp last)
        exact .expect (resolve_iff.mp create) kind
  · intro run
    cases run with
    | skip => exact .done
    | discard created => exact Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr created,.done⟩
    | assign created => exact Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr created,update_iff.mpr rfl⟩
    | expect created kind =>
      refine Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr created,expect_iff.mpr ?_⟩
      rw [State.expected,ite_eq_left kind]

end JsProof.Test262.Classes.ReturnFlow
