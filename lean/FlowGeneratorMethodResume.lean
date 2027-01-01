import FlowGeneratorMethodMachine

/-!
The iterator is marked as executing before control enters its body.
The initial argument is ignored, and each later argument becomes the
top stack value of the suspended continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

open GeneratorMethod (Invoked Resumed)

variable {A B : Type} {h t : Memory} {b : B}

def fetch (value : Option A) (k : A → Task B) : Task B :=
  match value with
  | some v => k v
  | none => .blocked "generator lookup"

def insist (ok : Bool) (next : Task B) : Task B :=
  if ok then next else .blocked "generator check"

theorem fetch_iff {value : Option A} {k : A → Task B} :
    Runs machine (fetch value k) h b t ↔
      ∃ v, value = some v ∧ Runs machine (k v) h b t := by
  cases value with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some v =>
    refine ⟨fun run => ⟨v,rfl,run⟩,?_⟩
    rintro ⟨_,eq,run⟩; cases eq; exact run

theorem insist_iff {ok : Bool} {next : Task B} :
    Runs machine (insist ok next) h b t ↔ ok = true ∧ Runs machine next h b t := by
  cases ok with
  | true => exact ⟨fun run => ⟨rfl,run⟩,And.right⟩
  | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩

def resume (sent : V) : Status → Task Boundary
  | .suspendedStart f => .send (f,[])
  | .suspendedYield f ps => .send (f.push sent,ps)
  | .completed => .read fun u => .done ⟨u,.completed,.normal ⟨.undef,true⟩⟩
  | .executing => .read fun u => .done ⟨u,.executing,.typeError⟩

theorem resume_iff {v : V} {s : Status} {r : Boundary} :
    Runs machine (resume v s) h r t ↔ Resumed h v s r ∧ t = r.memory := by
  constructor
  · intro run
    cases s with
    | suspendedStart f =>
      obtain ⟨steps,last⟩ := machine_iff.mp run
      exact ⟨.start steps,last⟩
    | suspendedYield f ps =>
      obtain ⟨steps,last⟩ := machine_iff.mp run
      exact ⟨.proceed steps,last⟩
    | completed => cases Runs.read_iff.mp run; exact ⟨.completed,rfl⟩
    | executing => cases Runs.read_iff.mp run; exact ⟨.executing,rfl⟩
  · rintro ⟨path,rfl⟩
    cases path with
    | start j | proceed j => exact journey j
    | completed | executing => exact .read .done

def invoke (n : Next) : Task Delivery :=
  .read fun before =>
    fetch (n.receiver.resolve before) fun state =>
    insist state.available <|
    fetch (n.sent.eval before) fun v =>
    .write (n.receiver.mark before .executing) <|
      (resume v state).bind fun r =>
        let after := n.receiver.mark r.memory r.state
        .write after (.done ⟨v,r.result,after⟩)

theorem invoke_iff {n : Next} {d : Delivery} :
    Runs machine (invoke n) h d t ↔ Invoked h n d ∧ t = d.memory := by
  rw [invoke,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨s,found,run⟩
    obtain ⟨ready,run⟩ := insist_iff.mp run
    obtain ⟨v,sent,run⟩ := fetch_iff.mp run
    obtain ⟨r,_,executed,finish⟩ := Runs.bind_iff.mp (Runs.write_iff.mp run)
    obtain ⟨state,rfl⟩ := resume_iff.mp executed
    cases Runs.write_iff.mp finish
    exact ⟨.delivered found ready sent state,rfl⟩
  · rintro ⟨inv,rfl⟩
    cases inv with
    | delivered found ready sent state =>
      exact ⟨_,found,insist_iff.mpr ⟨ready,fetch_iff.mpr ⟨_,sent,
        .write (Runs.bind_iff.mpr ⟨_,_,resume_iff.mpr ⟨state,rfl⟩,.write .done⟩)⟩⟩⟩

end JsProof.Test262.GeneratorMethodComposition
