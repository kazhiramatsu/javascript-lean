import FlowClassSpeciesFile
import FlowLinearGuard
import Test262SpeciesProbe

/-! Resolve the actual intrinsic. The two spellings perform different
reads even when their references initially denote the same object.
The helper tests constructibility only after the callability check. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayProbeVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesProbes (Realm V Action Native Reference initial Invalid)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
variable {p : SpeciesProbes.Program} {h t u : Realm}

open Test262.SpeciesProbes (standard identity query probe_exact)
variable {r : Reference} {obj : ObjectId} {answer : Bool}

def resolve (r : Reference) : Code ObjectId :=
  .read fun h =>
    if !r.member then fetch (SpeciesScripts.objectNamed h r.native.name) .done
    else fetch (SpeciesScripts.objectNamed h "Number") fun i =>
      fetch (h.node i) fun owner =>
        match owner.own r.native.key with
        | some (.data (.object id) ..) => .done id
        | _ => .blocked "missing Number method"

theorem resolved (r h) : Flow.Linear.Query.Reads h (resolve r) (r.resolve h) := by
  rw [Flow.Linear.Query.Reads,resolve,effect,Reference.resolve]
  cases r.member with
  | false =>
    cases SpeciesScripts.objectNamed h r.native.name <;> rfl
  | true =>
    cases SpeciesScripts.objectNamed h "Number" with
    | none => rfl
    | some i =>
      dsimp only [fetch,Bind.bind,Option.bind,Bool.not_true,ite_false,Bool.false_eq_true]
      cases h.node i with
      | none => rfl
      | some owner =>
        dsimp only [fetch]
        cases owner.own r.native.key with
        | none => rfl
        | some d =>
          cases d with
          | accessor => rfl
          | data v => cases v <;> rfl

theorem resolve_iff :
    Runs machine (resolve r) h obj t ↔ r.resolve h = some obj ∧ h = t := by
  rw [Flow.Linear.runs_iff,resolved]
  cases r.resolve h with
  | none => exact ⟨fun no => (by cases no),fun bad => by cases bad.1⟩
  | some i => exact ⟨fun yes => by cases yes;exact ⟨rfl,rfl⟩,
      fun ⟨yes,rfl⟩ => by cases yes;rfl⟩

def inspect (r : Reference) : Code Bool :=
  (resolve r).bind fun i => .read fun h =>
    require (SpeciesScripts.callable h (.object i) = true)
      (.done (SpeciesScripts.kind h i).constructible)

theorem inspect_iff : Runs machine (inspect r) initial answer t ↔
    Constructors.HelperReturns (.method r.native.method) answer ∧ initial = t := by
  rw [inspect,Runs.bind_iff,← probe_exact (r:=r)]
  constructor
  · rintro ⟨i,u,read,rest⟩
    obtain ⟨seen,rfl⟩ := resolve_iff.mp read
    rw [Runs.read_iff,require_iff] at rest
    obtain ⟨yes,finish⟩ := rest
    cases finish
    rw [query,seen]
    dsimp only [Bind.bind,Option.bind]
    rw [yes]
    exact ⟨rfl,rfl⟩
  · rintro ⟨probe,rfl⟩
    rw [(SpeciesProbes.probe r).1] at probe
    cases probe
    refine ⟨r.native.id,initial,resolve_iff.mpr ⟨identity r,rfl⟩,Runs.read_iff.mpr ?_⟩
    exact require_iff.mpr ⟨(SpeciesProbes.methods r.native).1,
      Runs.done_iff.mpr ⟨(SpeciesProbes.methods r.native).2.1,rfl⟩⟩

def ask (p : SpeciesProbes.Program) : Code Unit :=
  (inspect p.queried).bind fun b =>
    require (Harness.accepts (some true) (.flag b) (.flag p.answer) = true) (.done ())

def Question (p : SpeciesProbes.Program) :=
  Constructors.Binds (Properties.standard "Number") ["Number",p.queried.native.name]
    p.queried.native.method ∧ p.queried.resolve initial = some p.queried.native.id ∧
  ∃ actual, Constructors.HelperReturns (.method p.queried.native.method) actual ∧
    Harness.Returns (some true) (.flag actual) (.flag p.answer)

theorem ask_iff : Runs machine (ask p) initial () t ↔ Question p ∧ initial = t := by
  rw [ask,Runs.bind_iff]
  constructor
  · rintro ⟨b,u,probe,checked⟩
    obtain ⟨actual,rfl⟩ := inspect_iff.mp probe
    obtain ⟨ok,done⟩ := require_iff.mp checked
    exact ⟨⟨(standard _).2,identity _,b,actual,(Harness.accepts_iff ..).mp ok⟩,
      (Runs.done_iff.mp done).2⟩
  · rintro ⟨⟨_,_,b,probe,ok⟩,rfl⟩
    exact ⟨b,initial,inspect_iff.mpr ⟨probe,rfl⟩,require_iff.mpr ⟨(Harness.accepts_iff ..).mpr ok,.done⟩⟩

end JsProof.JSCert.Registered.ArrayProbeVM
