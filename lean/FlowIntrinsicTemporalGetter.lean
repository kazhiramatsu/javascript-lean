import FlowIntrinsicAssert
import FlowIntrinsicSnapshot
import Test262TemporalGetter

/-!
The Temporal getter scripts use a lexical const, not a Script var.
Reserve its uninitialized cell before evaluating the initializer and read
the initialized cell after allocating the descriptor. In both modes this
leaves the global object unchanged and the getter is never invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalGetterComposition
open Objects TemporalGetter IntrinsicPlans
open IntrinsicOwn (HasSlot WellFormed Observed)
open GeneratorMeta (V)
open TopLevel (Env)
open Flow (Runs)

variable {S : Type} {sys : Machine S} {h t u : Heap S} {p : TemporalGetter.Program}
  {strict : Bool} {global : Object} {i j g proto : ObjectId} {callable : ObjectId → Prop}

def cell (global : Object) : Env :=
  (Env.mk global []).push binding TopLevel.Kind.constant.initial

def reserve (strict : Bool) (global : Object) : Code S Env :=
  match (Env.mk global []).declare (.script strict) binding .constant with
  | none => .blocked "descriptor declaration failed"
  | some env => seq (ensure (env.read (.script strict) binding).isNone) (.done env)

theorem reserve_iff {e : Env} : Runs sys (reserve strict global) h e t ↔
    cell global = e ∧ h = t := by
  have canonical : Runs sys (reserve strict global) h (cell global) h := by
    apply seq_iff.mpr
    exact ⟨_,ensure_iff.mpr ⟨rfl,rfl⟩,.done⟩
  exact ⟨deterministic canonical,fun ⟨eq,state⟩ => by rw [← eq,← state]; exact canonical⟩

def install (strict : Bool) (before : Env) (j : ObjectId) : Code S Unit :=
  match before.initialize binding (.object j) with
  | none => .blocked "descriptor binding failed"
  | some after => ensure (decide (after.read (.script strict) binding = some (.object j)))

theorem install_iff : Runs sys (install strict (cell global) j) h () t ↔
    Bound strict global j ∧ h = t := by
  have canonical : Runs sys (install strict (cell global) j) h () h :=
    ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩
  exact ⟨fun run => ⟨bound strict global j,(deterministic canonical run).2⟩,
    fun ⟨_,eq⟩ => by rw [← eq]; exact canonical⟩

def program (strict : Bool) (p : TemporalGetter.Program) (global : Object) (i proto : ObjectId) :
    Code S Unit :=
  (reserve strict global).bind fun env =>
    (snapshot i proto p.site.key).bind fun j =>
      seq (install strict env j) (assertions p.site i j p.assertions)

theorem well_formed (fn : callable g) : WellFormed callable (field g) := by
  intro _ _ _ _ eq; cases eq; exact fn

theorem program_iff (slot : HasSlot h i p.site.key (field g)) (fn : callable g) :
    Trace (program strict p global i proto) h () t ↔
    ∃ j, IntrinsicOwn.getOwnDescriptor h i proto p.site.key = some (.normal (.object j),t) ∧
      IntrinsicOwn.Fresh h t proto j (field g) ∧ j ≠ i ∧ Bound strict global j ∧
      HasSlot t i p.site.key (field g) ∧ Observed p.site callable t i j p.assertions := by
  rw [trace_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,decl,rest⟩
    obtain ⟨rfl,rfl⟩ := reserve_iff.mp decl
    obtain ⟨j,_,alloc,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨obj,ne,old⟩ := fresh slot alloc
    obtain ⟨_,wrote,run⟩ := seq_iff.mp tail
    obtain ⟨fixed,rfl⟩ := install_iff.mp wrote
    obtain ⟨obs,rfl⟩ := (assertions_iff obj.result (well_formed fn)).mp run
    exact ⟨j,snapshot_iff.mp alloc,obj,ne,fixed,old,obs⟩
  · rintro ⟨j,hit,made,_,fixed,_,seen⟩
    exact ⟨cell global,h,reserve_iff.mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr
      ⟨j,t,snapshot_iff.mpr hit,seq_iff.mpr ⟨_,install_iff.mpr ⟨fixed,rfl⟩,
        (assertions_iff made.result (well_formed fn)).mpr ⟨seen,rfl⟩⟩⟩⟩

theorem executed_iff (slot : HasSlot h i p.site.key (field g)) (fn : callable g) :
    (∃ t, Trace (program strict p global i proto) h () t) ↔
      Executed strict p global callable h i proto g := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨_,yes⟩ := (program_iff slot fn).mp run
    exact ⟨_,_,yes⟩
  · rintro ⟨j,t,ok⟩
    exact ⟨t,(program_iff slot fn).mpr ⟨j,ok⟩⟩

def File (strict : Bool) (p : TemporalGetter.Program) : Prop :=
  p.property ∈ TemporalAPI.getters p.family ∧ p.assertions.isEmpty = false ∧
  ∀ (S : Type) (global : Object) (callable : ObjectId → Prop) (h : Heap S)
    (i proto g : ObjectId), HasSlot h i p.site.key (field g) → callable g →
      ∃ t, Trace (program strict p global i proto) h () t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨listed,nonempty,run⟩
    exact ⟨listed,nonempty,fun _ _ _ _ _ _ _ slot fn =>
      (executed_iff slot fn).mp (run _ _ _ _ _ _ _ slot fn)⟩
  · rintro ⟨listed,nonempty,run⟩
    exact ⟨listed,nonempty,fun _ _ _ _ _ _ _ slot fn =>
      (executed_iff slot fn).mpr (run _ _ _ _ _ _ _ slot fn)⟩

theorem realized (ok : File strict p) :
    ∃ h t : Heap Unit, Trace (program strict p {} 0 2) h () t := by
  let obj := ({} : Object).put p.site.key (field 1)
  let start : Heap Unit := ⟨[obj,{},{}],()⟩
  exact ⟨start,ok.2.2 Unit {} (· = 1) start 0 2 1 ⟨obj,rfl,Object.own_put _ _ _⟩ rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalGetter.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : TemporalGetter.Tokens} {p : TemporalGetter.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TemporalGetter.pass bind comment tokens parsed ok strict)

end JsProof.Test262.TemporalGetterComposition
