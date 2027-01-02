import JModelGeneratorNext
import JModelGeneratorData
import Test262GeneratorFormal

/-!
Execution of the formal is deferred to the first next call. The
operation reads the bound argument, applies the optional addition
and allocates the yielded result before installing the continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorParameter
open Test262 Objects GeneratorFormal
open GeneratorMeta (Store V key)
open Flow (Runs)
open Flow.Linear (Code effect fetch)
open GeneratorControlComposition (Fits engine)

abbrev Task := GeneratorNext.PlanFor Formal Store

def materialize (f : Formal) : Code Store V :=
  fetch (GeneratorMeta.formal f.name [f.name] [.number f.argument]) fun x =>
    match f.add with
    | none => .done (.primitive x)
    | some n => fetch (CallbackScripts.add (.primitive x) (.primitive (.number n))) .done

def action (f : Formal) : Code Store V :=
  (materialize f).bind fun v => .read fun h =>
    let (i,t) := make h v false
    .write t (.done (.object i))

theorem materialized (f : Formal) (h : Store) :
    effect (materialize f) h = f.value.map (·,h) := by
  rw [materialize,GeneratorMeta.formal,ite_eq_left rfl,formal]
  cases f.add with
  | none => rfl
  | some n =>
    change effect (fetch (CallbackScripts.add (.primitive (.number f.argument))
      (.primitive (.number n))) .done) h =
      (CallbackScripts.add (.primitive (.number f.argument)) (.primitive (.number n))).map (·,h)
    cases CallbackScripts.add (.primitive (.number f.argument)) (.primitive (.number n)) <;> rfl

theorem host_fits : Fits host action := by
  intro f h
  rw [action,Flow.Linear.sequence,materialized,host]
  cases f.value <;> rfl

abbrev sys := engine (GeneratorNext.memory (χ := Formal)) action
abbrev Trace {A : Type} (p : Task A) (s : GeneratorFormal.State) (a : A)
    (t : GeneratorFormal.State) := Flow.VM.Trace sys.expand (Flow.VM.start p s) (Flow.VM.start (.done a) t)

def inspect (i : ObjectId) (k : Key) (expected : V) : Task Unit :=
  .read fun s => if GeneratorData.load s.store i k 12 = some expected then .done ()
    else .blocked "unexpected data property"

def normal : Objects.Completion ObjectId → Task ObjectId
  | .normal i => .done i
  | _ => .blocked "abrupt generator completion"

def advance (it : ObjectId) : Task ObjectId :=
  (inspect it (key "next") (.object nextFn)).bind fun _ =>
    (GeneratorNext.resume make .undef).bind normal

variable {s t : GeneratorFormal.State} {it i : ObjectId} {k : Key} {v : V}

theorem inspected : Runs sys (inspect i k v) s () t ↔
    (∀ call, Get call s.store i k (.object i) 12 (.normal v,s.store)) ∧ s = t := by
  rw [inspect,Runs.read_iff,← GeneratorData.getter_independent]
  split <;> rename_i hit
  · exact ⟨fun h => ⟨hit,(Runs.done_iff.mp h).2⟩,fun ⟨_,eq⟩ => Runs.done_iff.mpr ⟨rfl,eq⟩⟩
  · exact ⟨fun h => (by cases h),fun h => False.elim (hit h.1)⟩

theorem normal_iff {r : Objects.Completion ObjectId} :
    Runs sys (normal r) s i t ↔ r = .normal i ∧ s = t := by
  cases r with
  | normal j =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨same,rfl⟩; cases same; exact .done
  | typeError | throwValue =>
    exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩

theorem next_iff : Runs sys (advance it) s i t ↔ Stepped it s i t := by
  rw [advance,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,method,tail⟩
    obtain ⟨read,rfl⟩ := inspected.mp method
    obtain ⟨_,_,run,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := normal_iff.mp last
    exact ⟨read,(GeneratorNext.resumed host_fits it).mp run⟩
  · rintro ⟨read,run⟩
    exact ⟨(),_,inspected.mpr ⟨read,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,(GeneratorNext.resumed host_fits it).mpr run,normal_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.JSCert.Registered.GeneratorParameter
