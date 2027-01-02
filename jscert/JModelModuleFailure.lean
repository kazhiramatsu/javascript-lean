import JModelModuleLogic
import JModelModuleRead
import JModelModuleFailureStore
import JModelModuleSyncCheck

/-!
Keep direct, early and forwarded imports distinct. Every initial heap
must witness a fresh throw and a comparison. The second read rethrows
the cached identity on the post-comparison heap without re-evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureFile

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleFailure
open ModuleDeferredComposition (guarded)
open FailureStore (Retained Compared)
open Flow (System)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {p : ModuleFailure.Program} {files : List Modules.File}

def Decoded (sys : System W Q R) (s : W) (files : List Modules.File) (p : ModuleFailure.Program) :=
  (∃ r d a e, files = [r,d] ∧ ModuleRead.Read sys Read.entry r s a s ∧
    ModuleRead.Read sys Read.effect d s e s ∧ p = ⟨r.name,a,d.name,e,none⟩) ∨
  (∃ r f d a b e, files = [r,f,d] ∧ ModuleRead.Read sys Read.entry r s a s ∧
    ModuleRead.Read sys Read.wrapper f s b s ∧ ModuleRead.Read sys Read.effect d s e s ∧
    p = ⟨r.name,a,d.name,e,some (f.name,b)⟩)

theorem decoded_iff : Decoded sys s files p ↔ Read.Reads files p := by
  simp only [Decoded,ModuleRead.read_iff,and_true]
  constructor
  · rintro (⟨_,_,_,_,rfl,root,body,rfl⟩ | ⟨_,_,_,_,_,_,rfl,root,via,body,rfl⟩)
    · exact .direct root body
    · exact .through root body via
  · intro h
    cases h with
    | direct r d => exact .inl ⟨_,_,_,_,rfl,r,d,rfl⟩
    | through r d f => exact .inr ⟨_,_,_,_,_,_,rfl,r,f,d,rfl⟩

def Ready (p : ModuleFailure.Program) :=
  Modules.Links p.db p.root .ready ∧ Modules.Links p.db p.owner .ready ∧
  p.route ∧ demands p.entry.key ∧
  SyncCheck.Answer p.before [] [p.owner] true ∧ SyncCheck.Answer p.after [] [p.owner] true

theorem ready_iff : Ready p ↔ Linked p := by
  simp only [Ready,SyncCheck.answer_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩; exact ⟨a,b,c,d,e,f⟩
  · intro h; exact ⟨h.root,h.target,h.identity,h.trigger,h.first,h.second⟩

def Twice (p : ModuleFailure.Program) (initial : ModuleFailure.Store) (id : Objects.ObjectId)
    (t : Cache) (u : ModuleFailure.Store) :=
  Retained p initial id t ∧ Compared p.entry.expected id t.state p.entry.origin u

theorem twice_iff {initial id t u} (ready : Ready p) :
    Twice p initial id t u ↔ Execution p initial id t u := by
  have linked := ready_iff.mp ready
  rw [Twice,FailureStore.retained_iff linked,FailureStore.compared_iff]
  constructor
  · rintro ⟨first,delivery⟩
    exact ⟨first,delivery,first.propagates _ u,by simp [Async.Value.same]⟩
  · intro h; exact ⟨h.firstThrow,h.comparison⟩

theorem second {initial id t u} (ready : Ready p) (run : Twice p initial id t u) :
    Flow.Runs (guarded (ModuleFailure.raise p.thrown)) (FailureStore.request (.name p.entry.key))
      {t with state := u} (.error id) {t with state := u} :=
  FailureStore.recorded (ready_iff.mp ready) run.1 _ u

def GraphObservation (sys : System W Q R) (s : W)
    (async : Bool) (files : List Modules.File) : Prop :=
  ∃ p, Decoded sys s files p ∧ ModuleSourceBinding.unique files = true ∧
    p.entry.origin.dynamicImport = async ∧ Ready p ∧
    ∀ initial, ∃ id t u, Twice p initial id t u

theorem file (sys : System W Q R) (s : W) {async : Bool} :
    ModuleFailure.Pass async files ↔ GraphObservation sys s async files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,h⟩
    have ok := ready_iff.mpr h.linked
    refine ⟨p,decoded_iff.mpr h.parsed,h.distinct,h.metadata,ok,?_⟩
    intro initial
    obtain ⟨id,t,u,run⟩ := h.runs initial
    exact ⟨id,t,u,(twice_iff ok).mpr run⟩
  · rintro ⟨p,parse,names,mode,ready,runs⟩
    refine ⟨p,decoded_iff.mp parse,names,mode,ready_iff.mp ready,?_⟩
    intro initial
    obtain ⟨id,t,u,run⟩ := runs initial
    exact ⟨id,t,u,(twice_iff ready).mp run⟩

end JsProof.JSCert.Registered.FailureFile
