import FlowClassStringGetterFields

/-! Counters are initialized by ordinary script commands. Capture the
    fresh identity only after all field definitions are complete. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open Values (Datum)

open StringScripts.StringFlow (plain plain_models command)

def commands (xs : StringScripts.Program) : Code Unit :=
  Flow.Series.compile (command plain StringForm.library) xs

theorem commands_iff {xs h t} :
    Runs machine (commands xs) h () t ↔ StringScripts.Runs StringForm.library h xs t :=
  Flow.VM.execution_iff.symm.trans (StringScripts.StringFlow.trace_iff plain_models)

def bindObject (name : String) (i : ObjectId) : Script Unit :=
  .read fun x => insist (x.heap.extra.binding name).isNone <|
    .write {x with heap.extra.locals := ⟨name,.object i,false⟩ :: x.heap.extra.locals}
      (.done ())

theorem bind_iff {name i x r} : Runs machine (bindObject name i) x () r ↔
    (x.heap.extra.binding name).isNone = true ∧
    r = {x with heap.extra.locals := ⟨name,.object i,false⟩ :: x.heap.extra.locals} ∧
    r.heap.extra.read name = some (.object i) := by
  rw [bindObject,Runs.read_iff]
  cases (x.heap.extra.binding name).isNone with
  | false =>
    constructor
    · intro no; cases no
    intro no; cases no.1
  | true =>
    constructor
    · intro ran
      rw [insist,ite_eq_left rfl,Runs.write_iff] at ran
      cases ran
      exact ⟨rfl,rfl,read_local _ _ _⟩
    rintro ⟨_,rfl,_⟩
    exact .write .done

def boot : Realm := ⟨StringScripts.initial,[]⟩

def setup (s : Subject) : Script Unit :=
  (world.embed (commands (counters s.counters))).bind fun _ =>
  (world.embed (allocate (StringScripts.proto 0))).bind fun i =>
  (Flow.Series.compile (defineAt i) s.fields).bind fun _ =>
    bindObject s.name i

theorem setup_iff {s r} :
    Runs machine (setup s) boot () r ↔ Declared s r := by
  rw [setup,Runs.bind_iff]
  constructor
  · rintro ⟨_,x,init,rest⟩
    obtain ⟨h,first,rfl⟩ := world.frame.mp init
    obtain ⟨i,y,alloc,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨u,made,rfl⟩ := world.frame.mp alloc
    obtain ⟨_,t,built,bind⟩ := Runs.bind_iff.mp rest
    have fresh : h.allocate (StringScripts.proto 0) = (i,u) :=
      Option.some.inj (Flow.Linear.runs_iff.mp made)
    exact ⟨h,i,u,t,commands_iff.mp first,fresh,fields_iff.mp built,bind_iff.mp bind⟩
  rintro ⟨h,i,u,t,init,alloc,built,bind⟩
  refine ⟨(),_,world.frame.mpr ⟨h,commands_iff.mpr init,rfl⟩,?_⟩
  have made : Runs machine (allocate (StringScripts.proto 0)) h i u :=
    Flow.Linear.runs_iff.mpr (congrArg some alloc)
  exact .bind (world.frame.mpr ⟨u,made,rfl⟩) (.bind (fields_iff.mpr built) (bind_iff.mpr bind))

end JsProof.Test262.StringGetter.GetterFlow
