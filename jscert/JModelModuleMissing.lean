import JModelModuleRead
import JModelModuleMissingSearch
import JModelModuleFailureQueue
import Test262ModuleMissing

/-!
A missing dependency rejects its import without running any module
body. Recover the exact request under the original load budget from
the relational route and the universal untouched-store guarantee.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MissingFile
open Test262 Test262.ModuleMissing
open Flow.Linear (machine)
open Flow (System Runs)
open MissingSearch (Found bounded_iff)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {p : ModuleMissing.Program} {files : List Modules.File}

def Decoded (sys : System W Q R) (s : W) (files : List Modules.File) (p : ModuleMissing.Program) :=
  ∃ r a b entry write child, files = [r,a,b] ∧
    ModuleRead.Read sys Read.entry r s entry s ∧ ModuleRead.Read sys Read.guarded a s write s ∧
    ModuleRead.Read sys Read.child b s child s ∧ p = ⟨r.name,entry,a.name,write,b.name,child⟩

theorem decoded_iff : Decoded sys s files p ↔ Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,root,mid,child,rfl⟩
    exact .graph (ModuleRead.read_iff.mp root).1 (ModuleRead.read_iff.mp mid).1
      (ModuleRead.read_iff.mp child).1
  · intro h
    cases h with
    | graph a b c =>
      exact ⟨_,_,_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨a,rfl⟩,
        ModuleRead.read_iff.mpr ⟨b,rfl⟩,ModuleRead.read_iff.mpr ⟨c,rfl⟩,rfl⟩

def Rejects (p : ModuleMissing.Program) :=
  Found p.db (Modules.loadBudget p.db) [] [p.main] p.request ∧
  ∀ id, ∃ q, Runs machine (FailureQueue.missingImport id) {} id q ∧ FailureQueue.Final q

theorem before_body {A : Type} (h : Rejects p) (body : W → Except Nat A × W) (id : Nat) (s : W) :
    ModuleMissing.enter p.db p.main id body s = some (.error id,s) :=
  (bounded_iff.mp h.1).2 id body s

def GraphObservation (sys : System W Q R) (s : W)
    (files : List Modules.File) : Prop :=
  ∃ p, Decoded sys s files p ∧ ModuleSourceBinding.unique files = true ∧ p.closed ∧
    Modules.Links p.db p.name .ready ∧ Rejects p

theorem file (sys : System W Q R) (s : W) :
    ModuleMissing.Pass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,decoded_iff.mpr h.parsed,h.distinct,h.requests,h.linked,
      bounded_iff.mpr ⟨h.route,h.noEffects⟩,fun id =>
        (FailureQueue.check_iff (FailureQueue.missing id)).mpr (h.caught id)⟩
  · rintro ⟨p,parsed,names,closed,links,missing,queue⟩
    obtain ⟨route,unchanged⟩ := bounded_iff.mp missing
    exact ⟨p,decoded_iff.mp parsed,names,closed,links,route,route.lookup,route.noLink,
      unchanged,fun id => (FailureQueue.check_iff (FailureQueue.missing id)).mp (queue id)⟩

end JsProof.JSCert.Registered.MissingFile
