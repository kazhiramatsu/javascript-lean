import JModelModuleRead
import JModelModuleImportAbort
import FlowModuleLiveFile
import Test262ModuleShadow

/-!
The target realm loads and runs its source before namespace access.
A missing export is reached on successful import. A thrown initializer
and a syntax failure are different paths. Only a number crosses the
boundary unchanged. The two rejection objects have realm-local indices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ShadowImport
open Test262 Test262.ModuleShadow
open Test262.ModuleImportReaction (Engine)
open Test262.ModuleLiveComposition (Created Trace instantiate_iff trace_iff)
open Flow (Plan System Runs)

variable {W Q R : Type} {sys : System (ModuleLive.Env × W) Q R}
  {jobs : System (Engine × W) Q R} {w : W}
  {g : Modules.File} {k : String} {d : Dependency} {r : Projection}

def inspect (db : Modules.Table) (name key : String) : Plan (ModuleLive.Env × W) Q R Projection :=
  .read fun st =>
    match project db st.1 name key with
    | some result => .done result
    | none => .blocked "unsupported namespace access"

theorem inspect_iff {db : Modules.Table} {name : String} {s : ModuleLive.Env} :
    Runs sys (inspect db name k) (s,w) r (s,w) ↔ Projected db s name k r := by
  rw [inspect,Runs.read_iff]
  dsimp only
  constructor
  · intro run
    cases ok : project db s name k with
    | none => rw [ok] at run; cases run
    | some result => rw [ok] at run; cases run; exact projected ok
  · intro h
    cases h with
    | missing own => rw [project,own]; exact .done
    | numeric _ own read =>
      simp only [project,own,read,↓reduceIte]
      exact .done

def Guest (sys : System (ModuleLive.Env × W) Q R) (w : W) (g : Modules.File) (k : String) :
    Dependency → Projection → Prop
  | .variableDecl x n,r =>
    let db := table g.name x n
    let unit := leaf g.name x n
    Modules.admissible (ModuleLive.record unit.code) = true ∧
    Modules.Links db g.name .ready ∧ ModuleNamespace.has db g.name (.name "then") = some false ∧
    ∃ s t, Created db [] [unit] s ∧ Trace db s [unit] t ∧
      Runs sys (inspect db g.name k) (t,w) r (t,w)
  | .raises msg,r => Modules.Links (emptyTable g.name) g.name .ready ∧ r = .raised msg
  | .badSequence,r =>
    Modules.javascript g.source = some (.invalid site) ∧ ¬ Modules.Permitted site ∧
      Modules.Loads [(g.name,.invalid site)] [] [g.name] (.failed g.name site) ∧ r = .syntax

theorem guest_iff : Guest sys w g k d r ↔ LoadedDependency g k d r := by
  constructor
  · cases d with
    | variableDecl x n =>
      rintro ⟨valid,link,noThen,s,t,created,trace,seen⟩
      exact .bound (s := s) (t := t)
        ⟨valid,link,noThen,instantiate_iff.mp created,trace_iff.mp trace,inspect_iff.mp seen⟩
    | raises msg => rintro ⟨link,rfl⟩; exact .thrown link
    | badSequence => rintro ⟨bad,excluded,fail,rfl⟩; exact .invalid ⟨bad,excluded,fail⟩
  · intro h
    cases h with
    | bound entry =>
      exact ⟨entry.valid,entry.link,entry.noThen,_,_,instantiate_iff.mpr entry.created,
        trace_iff.mpr entry.executed,inspect_iff.mpr entry.delivered⟩
    | thrown link => exact ⟨link,rfl⟩
    | invalid bad => exact ⟨bad.rejected,bad.forbidden,bad.failure,rfl⟩

def Converted (o : Test262.Async.Outcome) : Prop :=
  o = ModuleImportFailure.failed ∧
  (∀ msg, ErrorAt .typeError msg) ∧ (∀ msg, ImportAbort.Inspected msg) ∧
  (Side.caller,ModuleImportFailure.location) ≠ (Side.guest,ModuleImportFailure.location)

theorem converted_iff {o : Test262.Async.Outcome} : Converted o ↔ CallerError o := by
  constructor
  · rintro ⟨out,proto,observed,realms⟩
    exact ⟨out,proto,fun msg => ImportAbort.inspected_iff.mp (observed msg),realms⟩
  · intro h
    exact ⟨h.rejected,h.prototype,fun msg => ImportAbort.inspected_iff.mpr (h.observed msg),
      h.separate⟩

def Crossed : Projection → Expect → Prop
  | .numeric v,.number n => v = Values.Number.ofNat n
  | .missing,.typeError => Converted Projection.missing.outer
  | .raised msg,.typeError => ErrorAt .error msg ∧ Converted (Projection.raised msg).outer
  | .syntax,.typeError => (∀ msg, ErrorAt .syntaxError msg) ∧ Converted Projection.syntax.outer
  | _,_ => False

theorem crossed_iff {e : Expect} : Crossed r e ↔ Transfer r e := by
  constructor
  · cases r <;> cases e <;> intro h
    · cases h; exact .wrapped _ _ rfl rfl
    · cases h
    · cases h
    · exact .missing rfl (converted_iff.mp h)
    · cases h
    · exact .thrown _ h.1 rfl (converted_iff.mp h.2)
    · cases h
    · exact .invalid h.1 rfl (converted_iff.mp h.2)
  · intro h
    cases h with
    | wrapped _ _ eq _ => exact eq
    | missing _ err => exact converted_iff.mpr err
    | thrown _ old _ err => exact ⟨old,converted_iff.mpr err⟩
    | invalid old _ err => exact ⟨old,converted_iff.mpr err⟩

def Observe (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W) (f g : Modules.File) (c : Client) (d : Dependency) : Prop :=
  ModuleSourceBinding.unique [f,g] = true ∧ c.request = g.name ∧
  ∃ r, Guest sys w g c.key d r ∧
    ∀ early late, ModuleDelivery.Delivered jobs w r.inner early false ∧
      Crossed r c.expected ∧ ModuleDelivery.Delivered jobs w r.outer late true

def GraphObservation (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W)
    (files : List Modules.File) : Prop :=
  ModuleRead.Pair sys ([],w) Read.client Read.dependency files (Observe sys jobs w)

theorem file (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W) {files : List Modules.File} :
    ModuleShadow.Pass files ↔ GraphObservation sys jobs w files := by
  unfold GraphObservation
  rw [ModuleRead.pair_iff]
  constructor
  · rintro ⟨f,g,c,d,r,order,h⟩
    refine ⟨f,g,c,d,order,h.caller,h.guest,h.unique,h.requested,r,guest_iff.mpr h.loaded,?_⟩
    intro early late
    have view := h.observed early late
    exact ⟨ModuleDelivery.delivered_iff.mpr view.react,crossed_iff.mpr view.assertion,
      ModuleDelivery.delivered_iff.mpr view.done⟩
  · rintro ⟨f,g,c,d,order,caller,guest,names,asked,r,loaded,observe⟩
    refine ⟨f,g,c,d,r,order,caller,guest,names,asked,guest_iff.mp loaded,?_⟩
    intro early late
    obtain ⟨first,test,last⟩ := observe early late
    exact ⟨ModuleDelivery.delivered_iff.mp first,crossed_iff.mp test,
      ModuleDelivery.delivered_iff.mp last⟩

end JsProof.JSCert.Registered.ShadowImport
