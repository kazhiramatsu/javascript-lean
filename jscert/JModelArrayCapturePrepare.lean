import JModelArrayCaptureMethods
import JModelArraySpeciesSetup

/-! Declaration order matters. The exported array, if any, exists
before constructor allocation. Resolve the source after all receiver
writes and allocate callbacks before checking the constructor slot. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

open Test262.SpeciesScripts.SpeciesFlow (stmt save save_effect path_iff)
open Test262.SpeciesCaptures (closure callback Prepared)
open SpeciesPropertyVM (newClosure)

def pick {A : Type} (read : Realm → Option A) : Code A := .read fun h => fetch (read h) .done

theorem pick_iff {A : Type} {read : Realm → Option A} {a : A} :
    Runs machine (pick read) h a t ↔ read h = some a ∧ h = t := by
  rw [pick,Runs.read_iff]
  cases read h with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | some x =>
    rw [fetch,Runs.done_iff]
    exact ⟨fun ⟨rfl,eq⟩ => ⟨rfl,eq⟩,fun ⟨yes,eq⟩ => ⟨Option.some.inj yes,eq⟩⟩

theorem save_iff {fresh name v} : Runs machine (save fresh name v) h () t ↔
    SpeciesScripts.bind fresh h name v = some t := by
  rw [Flow.Linear.runs_iff,save_effect]
  cases SpeciesScripts.bind fresh h name v <;> constructor <;> intro e <;> cases e <;> rfl

def newActor : Code ObjectId :=
  (newClosure 0).bind fun i => .read fun t =>
    .write {t with extra := {t.extra with methods := (i,⟨true,true⟩) :: t.extra.methods}} (.done i)

theorem actor_effect (h) : effect newActor h = some (closure h) := rfl

def handler : Operation → Code V
  | .edit .. => .done .undef
  | .map | .filter =>
    (newClosure 0).bind fun cb => .read fun t =>
      .write (SpeciesScripts.register t cb .empty) (.done (.object cb))

theorem handler_iff {op v} : Runs machine (handler op) h v t ↔ callback h op = (v,t) := by
  rw [Flow.Linear.runs_iff]
  have eq : effect (handler op) h = some (callback h op) := by cases op <;> rfl
  rw [eq]
  exact ⟨Option.some.inj,congrArg some⟩

def prepare (p : SpeciesCaptures.Program) : Code SpeciesCaptures.Plan :=
  (Flow.Series.compile stmt p.code.declarations).bind fun _ =>
  newActor.bind fun actor =>
  (save true p.fn (.object actor)).bind fun _ =>
  (Flow.Series.compile stmt p.receiver).bind fun _ =>
  (pick fun h => SpeciesScripts.objectNamed h p.source).bind fun source =>
  (handler p.operation).bind fun cb => .read fun t =>
    require ((SpeciesScripts.kind t actor).constructible = true)
      (.done ⟨actor,source,p.code,p.operation,cb⟩)

theorem prepared : Runs machine (prepare p) initial plan h ↔ Prepared p plan h := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,declared,rest⟩
    obtain ⟨actor,b,created,rest⟩ := Runs.bind_iff.mp rest
    rw [Flow.Linear.runs_iff,actor_effect] at created
    have pair := Option.some.inj created
    obtain ⟨_,d,saved,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,e,modified,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨source,x,seen,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨found,rfl⟩ := pick_iff.mp seen
    obtain ⟨cb,t,allocated,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨kind,done⟩ := require_iff.mp (Runs.read_iff.mp rest)
    cases done
    refine ⟨a,d,e,source,cb,path_iff.mp (Flow.VM.execution_iff.mpr declared),?_,
      path_iff.mp (Flow.VM.execution_iff.mpr modified),found,handler_iff.mp allocated,?_,?_⟩
    · rw [pair]
      exact save_iff.mp saved
    · rw [pair]
      exact SpeciesEdits.slot_iff.mp kind
    · rw [pair]
  · rintro ⟨a,d,e,source,cb,declared,saved,modified,found,allocated,kind,rfl⟩
    refine ⟨(),a,Flow.VM.execution_iff.mp (path_iff.mpr declared),
      Runs.bind_iff.mpr ⟨(closure a).1,(closure a).2,Flow.Linear.runs_iff.mpr (actor_effect a),?_⟩⟩
    refine Runs.bind_iff.mpr ⟨(),d,save_iff.mpr saved,Runs.bind_iff.mpr
      ⟨(),e,Flow.VM.execution_iff.mp (path_iff.mpr modified),?_⟩⟩
    exact Runs.bind_iff.mpr ⟨source,e,pick_iff.mpr ⟨found,rfl⟩,Runs.bind_iff.mpr
      ⟨cb,h,handler_iff.mpr allocated,Runs.read_iff.mpr
        (require_iff.mpr ⟨SpeciesEdits.slot_iff.mpr kind,.done⟩)⟩⟩

end JsProof.JSCert.Registered.SpeciesCaptureVM
