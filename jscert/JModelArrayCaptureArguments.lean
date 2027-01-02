import JModelArrayCaptureCall

/-! Read name, object, count and both own descriptors from the post-heap.
The VM checks an actual decoded count and cannot choose a value supplied
by the expected expression. -/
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

open Test262.SpeciesCaptures (Captures Present decode decode_iff)
open Test262.SpeciesScripts (objectNamed)
variable {name : String}

def argument (name : String) : Code Nat :=
  (pick fun h => objectNamed h name).bind fun i =>
  (pick fun h => h.node i).bind fun o =>
  fetch (decode o) fun n =>
    require (o.own Assign.lengthKey = some (Arguments.size 1))
      (require (o.own (Assign.indexKey 0) = some (.fresh (SpeciesScripts.index n))) (.done n))

theorem argument_iff : Runs machine (argument name) h n t ↔ Present h name n ∧ h = t := by
  rw [argument,Runs.bind_iff]
  constructor
  · rintro ⟨i,u,id,more⟩
    obtain ⟨found,rfl⟩ := pick_iff.mp id
    obtain ⟨o,z,obj,rest⟩ := Runs.bind_iff.mp more
    obtain ⟨live,rfl⟩ := pick_iff.mp obj
    cases seen : decode o with
    | none => rw [seen] at rest;cases rest
    | some m =>
      rw [seen,fetch,require_iff,require_iff,Runs.done_iff] at rest
      obtain ⟨arity,size,rfl,rfl⟩ := rest
      have cap : Captures o m := ⟨arity,size⟩
      exact ⟨⟨_,_,found,live,cap,(decode_iff cap).mp seen⟩,rfl⟩
  · rintro ⟨⟨i,o,found,live,cap,bound⟩,rfl⟩
    refine ⟨i,h,pick_iff.mpr ⟨found,rfl⟩,Runs.bind_iff.mpr ⟨o,h,pick_iff.mpr ⟨live,rfl⟩,?_⟩⟩
    rw [(decode_iff cap).mpr bound,fetch,require_iff,require_iff]
    exact ⟨cap.1,cap.2,.done⟩

def insist (check : Realm → Option Bool) : Code Unit :=
  (pick check).bind fun b => require (b = true) (.done ())

theorem insist_iff {check : Realm → Option Bool} : Runs machine (insist check) h () t ↔
    check h = some true ∧ h = t := by
  rw [insist,Runs.bind_iff]
  constructor
  · rintro ⟨b,u,read,test⟩
    obtain ⟨seen,rfl⟩ := pick_iff.mp read
    obtain ⟨rfl,done⟩ := require_iff.mp test
    cases done
    exact ⟨seen,rfl⟩
  · rintro ⟨seen,rfl⟩
    exact ⟨true,h,pick_iff.mpr ⟨seen,rfl⟩,require_iff.mpr ⟨rfl,.done⟩⟩

def observe (p : SpeciesCaptures.Program) : Code Nat :=
  (insist (SpeciesCaptures.before p)).bind fun _ =>
  (argument p.code.args).bind fun n =>
  require (SpeciesScripts.compare (SpeciesScripts.index 1) p.claims.length = true) <|
    require (SpeciesScripts.compare (SpeciesScripts.index n) p.claims.first = true) <|
    (insist (SpeciesCaptures.identity p)).bind fun _ => .done n

theorem observed : Runs machine (observe p) h n t ↔ SpeciesCaptures.Observed p h n ∧ h = t := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,pre,rest⟩
    obtain ⟨before,rfl⟩ := insist_iff.mp pre
    obtain ⟨m,z,read,after⟩ := Runs.bind_iff.mp rest
    obtain ⟨present,rfl⟩ := argument_iff.mp read
    rw [require_iff,require_iff,Runs.bind_iff] at after
    obtain ⟨arity,size,_,w,seen,done⟩ := after
    obtain ⟨same,rfl⟩ := insist_iff.mp seen
    cases done
    exact ⟨⟨SpeciesCaptures.before_iff.mp before,present,SpeciesCaptures.compare_iff.mp arity,
      SpeciesCaptures.compare_iff.mp size,SpeciesCaptures.identity_iff.mp same⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    refine ⟨(),h,insist_iff.mpr ⟨SpeciesCaptures.before_iff.mpr ok.earlier,rfl⟩,
      Runs.bind_iff.mpr ⟨n,h,argument_iff.mpr ⟨ok.arguments,rfl⟩,?_⟩⟩
    rw [require_iff,require_iff,Runs.bind_iff]
    exact ⟨SpeciesCaptures.compare_iff.mpr ok.arity,SpeciesCaptures.compare_iff.mpr ok.size,
      (),h,insist_iff.mpr ⟨SpeciesCaptures.identity_iff.mpr ok.result,rfl⟩,.done⟩

end JsProof.JSCert.Registered.SpeciesCaptureVM
