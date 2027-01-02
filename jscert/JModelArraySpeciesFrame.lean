import FlowDescriptorsStatement
import FlowLinearGuard
import Test262SpeciesProperty

/-!
Share heap nodes with the descriptor interpreter. Its local scratch
space includes the constructor's this binding and verification state.
On return the species interpreter retains its own metadata and all
writes to the shared nodes. No intermediate program is run atomically.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine Code require require_iff)
open Test262.SpeciesProperties (Constructor Property Store Realm setupStore propertyCall Installed
  verification project Verified)
variable {S T A R : Type} {s u : S} {a : A} {h t : Heap T}

/-- Replace local storage, preserving all reads and heap writes. -/
def frame (s : S) : Flow.Plan (Heap S) Empty R A → Code (Heap T) (A × S)
  | .done a => .done (a,s)
  | .blocked msg => .blocked msg
  | .read k => .read fun h => frame s (k ⟨h.nodes,s⟩)
  | .write v next => .read fun h =>
    .write {h with nodes:=v.nodes} (frame v.extra next)
  | .request q _ => nomatch q

theorem frame_iff {sys : Flow.System (Heap S) Empty R} {p : Flow.Plan (Heap S) Empty R A} :
    Runs machine (frame s p) h (a,u) t ↔
      h.extra = t.extra ∧ Runs sys p ⟨h.nodes,s⟩ a ⟨t.nodes,u⟩ := by
  induction p generalizing h s with
  | done b =>
    cases h
    cases t
    constructor
    · intro done
      cases done
      exact ⟨rfl,.done⟩
    · rintro ⟨eq,done⟩
      cases done
      cases eq
      exact .done
  | blocked => exact ⟨fun bad => (by cases bad),fun ⟨_,bad⟩ => (by cases bad)⟩
  | read k ih =>
    rw [frame,Flow.Runs.read_iff,Flow.Runs.read_iff,ih]
  | write v next ih =>
    rw [frame,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.write_iff,ih]
  | request q => nomatch q

variable {c : Constructor} {i : ObjectId} {before after : Realm} {finalStore : Store}
  {strict : Bool} {name : String} {p : Property}

def define (c : Constructor) (i : ObjectId) : Code Realm Unit :=
  .read fun h =>
    (frame (setupStore h i c).extra (Descriptors.expr (propertyCall c))).bind fun out =>
      require (out.1 = .normal (.object i) ∧ out.2.invalid = false ∧
        out.2.arrays = h.extra.arrays) (.done ())

theorem define_iff : Runs machine (define c i) before () after ↔ Installed before i c after := by
  rw [define,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,slots⟩,t,go,test⟩
    obtain ⟨⟨same,valid,arrays⟩,done⟩ := require_iff.mp test
    change r = .normal (.object i) at same
    subst r
    cases done
    obtain ⟨extra,expr⟩ := (frame_iff (sys:=Descriptors.isolated)).mp go
    refine ⟨⟨after.nodes,slots⟩,Descriptors.expr_iff.mp expr,valid,arrays,?_⟩
    change after = {before with nodes:=after.nodes}
    rw [show ({before with nodes:=after.nodes} : Realm) = ⟨after.nodes,before.extra⟩ from rfl,extra]
  · rintro ⟨store,eval,valid,arrays,rfl⟩
    exact ⟨(.normal (.object i),store.extra),{before with nodes:=store.nodes},(frame_iff (sys:=Descriptors.isolated)).mpr
      ⟨rfl,Descriptors.expr_iff.mpr eval⟩,require_iff.mpr ⟨⟨rfl,valid,arrays⟩,.done⟩⟩

def Probe (strict : Bool) (h : Realm) (name : String) (p : Property) (t : Store) :=
  Flow.VM.Trace Descriptors.expansion
    (Flow.VM.start (Descriptors.checked strict true (verification name p)) (project h))
    (Flow.VM.start (.done ()) t)

theorem probe_iff : Probe strict before name p finalStore ↔
    DescriptorScripts.Acts strict true (project before) (verification name p) finalStore :=
  Flow.VM.execution_iff.trans Descriptors.checked_iff

theorem observed : Probe strict before name p finalStore ↔ Verified before name p finalStore := by
  rw [probe_iff]
  constructor
  · intro act
    exact ⟨act.1.2,act.2⟩
  · intro ok
    exact DescriptorScripts.step_iff.mp (ok.both_modes strict)

end JsProof.JSCert.Registered.SpeciesPropertyVM
