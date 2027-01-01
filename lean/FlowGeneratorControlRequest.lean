import FlowGeneratorControlMemory
import FlowGeneratorControlFinally

/-! A protocol request checks its receiver, evaluates its argument, enters
one segment and settles the result. Each suspension saves the actual
continuation and each completion installs the completed status. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)
open GeneratorControl (Memory Observation Send Target Accepted)
open Flow.Linear (fetch insist)
abbrev Frame := GeneratorControl.State
abbrev Task := Flow.Plan Frame Operation V
abbrev expand := Flow.Linear.Port.expand memory operation
abbrev sys := engine memory operation

def prepare (msg : Send) : Code Memory V :=
  .read fun h => insist (h.sameGenerator [] msg.target) (input [] msg.input)

def enter (q : Request) : Task Observation :=
  .read fun s => (lower memory (s.status.continueWith s.memory.body q)).bind fun receipt =>
    let (o,t) := GeneratorControl.observe q receipt
    .write t (.done o)

def invoke (msg : Send) : Task Observation :=
  (Flow.Linear.Port.includeCode memory (prepare msg)).bind fun v =>
    enter ⟨msg.method,v⟩

variable {msg : Send} {v : V} {s u t : Frame} {q : Request} {o : Observation}

theorem prepared :
    Runs sys (Flow.Linear.Port.includeCode memory (prepare msg)) s v u ↔
      s.memory.sameGenerator [] msg.target = true ∧
      msg.input.eval s.memory [] = some (v,u.memory) ∧ u.status = s.status := by
  rw [Flow.Linear.Port.runs,prepare,effect,Flow.Linear.test]
  change (∃ t, ((guard (s.memory.sameGenerator [] msg.target) : Option Unit) >>=
    fun _ => effect (input [] msg.input) s.memory) = some (v,t) ∧
      u = { s with memory := t }) ↔ _
  cases s.memory.sameGenerator [] msg.target
  · constructor
    · rintro ⟨_,bad,_⟩; cases bad
    · rintro ⟨bad,_⟩; cases bad
  · change (∃ t, effect (input [] msg.input) s.memory = some (v,t) ∧ _) ↔ _
    rw [input_eq]
    constructor
    · rintro ⟨_,eq,rfl⟩; exact ⟨rfl,eq,rfl⟩
    · rintro ⟨_,eq,status⟩; exact ⟨_,eq,by rw [← status]⟩

theorem entered :
    Runs sys (enter q) s o t ↔ ∃ r,
      GeneratorControl.Trace GeneratorControl.host
        (s.status.continueWith s.memory.body q) s.memory r ∧
      (o,t) = GeneratorControl.observe q r := by
  rw [enter,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨r,z,ran,out⟩
    obtain ⟨tr,rfl⟩ := fits.runs.mp ran
    exact ⟨r,tr,by cases out; rename_i h; cases h; rfl⟩
  · rintro ⟨r,tr,eq⟩
    refine ⟨r,_,fits.complete (l := memory) tr rfl,?_⟩
    rw [← eq]
    exact .write .done

theorem invoked : Runs sys (invoke msg) s o t ↔ GeneratorControl.Invoked s msg (o,t) := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨v,u,first,rest⟩
    obtain ⟨same,eval,status⟩ := prepared.mp first
    obtain ⟨r,tr,eq⟩ := entered.mp rest
    rw [status] at tr
    exact ⟨same,v,u.memory,r,eval,tr,eq⟩
  · rintro ⟨same,v,h,r,eval,tr,eq⟩
    exact ⟨v,⟨h,s.status⟩,prepared.mpr ⟨same,eval,rfl⟩,entered.mpr ⟨r,tr,eq⟩⟩

theorem visited {op : Operation} :
    Visits expand (invoke msg) s op t ↔
      ∃ v u, Runs sys (Flow.Linear.Port.includeCode memory (prepare msg)) s v u ∧
        Reaches GeneratorControl.host
          (u.status.continueWith u.memory.body ⟨msg.method,v⟩) u.memory op t.memory ∧
        t.status = u.status := by
  rw [invoke,Visits.bind_iff]
  constructor
  · rintro (bad|⟨v,u,head,visit⟩)
    · exact False.elim (Flow.Linear.Port.visits bad)
    · cases visit with
      | read rest =>
        rcases Visits.bind_iff.mp rest with ran|⟨_,_,_,bad⟩
        · obtain ⟨reach,eq⟩ := fits.visits.mp ran
          exact ⟨v,u,head,reach,by rw [eq]; rfl⟩
        · cases bad; rename_i bad; cases bad
  · rintro ⟨v,u,head,reach,eq⟩
    refine .inr ⟨v,u,head,.read (Visits.bind_iff.mpr (.inl (fits.visits.mpr ⟨reach,?_⟩)))⟩
    change t = ⟨t.memory,u.status⟩
    rw [← eq]

end JsProof.Test262.GeneratorControlComposition
