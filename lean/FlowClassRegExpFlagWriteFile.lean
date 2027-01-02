import FlowClassRegExpFlagWriteProbe

/-! Prove the complete helper script in any standard starting realm.
    Strict assignment reaches TypeError even in the case where the
    sloppy helper reports a successful write of an unchanged value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagWrite.WriteFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence isolate isolate_eq Cell insist expectTrue Confirms)
open StringFlags (Scope Realm Literal prototype origin create reading)
open StringFlags.FlagFlow (handler handles)
open StringScripts (World)
open StringScripts.StringFlow (V)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open RegexpFlagAccess (Standard)
open RegexpFlagAccess.AccessFlow (valueAt valueAt_effect)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)

def validate (p : Program) (o : Observation) : Plan Unit :=
  insist (decide (o.reported = p.writable)) <|
    match p.expected with
    | some b => expectTrue (Harness.same o.last (.flag b))
    | none => .done ()

def program (p : Program) : Plan Unit :=
  insist p.rx.valid <| .read fun r => Flow.Linear.fetch (r.heap.node prototype) fun obj =>
    insist (decide ((obj.own p.f.key).isSome = p.present)) <|
      (allocate p.rx.flags).bind fun i => (trial i p.f p.trial).bind (validate p)

def Trace (p : Program) (r t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) r) (Flow.VM.start (.done ()) t)

theorem validate_iff {p r t} :
    Flow.Runs machine (validate p ⟨.flag p.answer,false,.flag p.answer,
      Harness.same (.flag p.answer) p.trial,.flag p.answer⟩) r () t ↔
      Harness.same (.flag p.answer) p.trial = p.writable ∧
      Harness.same (.flag p.answer) (.flag (p.expected.getD p.answer)) = true ∧ t = r := by
  dsimp only [validate,insist]
  by_cases yes : Harness.same (.flag p.answer) p.trial = p.writable
  · rw [decide_eq_true yes,ite_eq_left rfl]
    cases p.expected with
    | none =>
      rw [Flow.Runs.done_iff,Harness.same_iff]
      exact ⟨fun ⟨_,eq⟩ => ⟨yes,rfl,eq.symm⟩,fun hit => ⟨rfl,hit.2.2.symm⟩⟩
    | some b =>
      rw [(Confirms.test _ _).run]
      exact ⟨fun hit => ⟨yes,hit⟩,And.right⟩
  rw [decide_eq_false yes,ite_eq_right (by decide : ¬ (false = true))]
  exact ⟨fun hit => (by cases hit),fun hit => False.elim (yes hit.1)⟩

theorem trace_iff {r p t} (std : Standard r) :
    Trace p r t ↔ p.rx.valid = true ∧ p.present = true ∧
      Harness.same (.flag p.answer) p.trial = p.writable ∧
      Harness.same (.flag p.answer) (.flag (p.expected.getD p.answer)) = true ∧
      t = (create r p.rx.flags).2 := by
  rw [Trace,Flow.Linear.trace_iff,program]
  cases valid : p.rx.valid with
  | false => exact ⟨fun no => (nomatch no),fun no => (nomatch no.1)⟩
  | true =>
    rw [insist,ite_eq_left rfl,effect,std]
    dsimp only [Flow.Linear.fetch]
    rw [StringFlags.native]
    cases present : p.present with
    | false => exact ⟨fun no => (nomatch no),fun no => (nomatch no.2.1)⟩
    | true =>
      change effect ((allocate p.rx.flags).bind fun i =>
        (trial i p.f p.trial).bind (validate p)) r = _ ↔ _
      rw [sequence,allocate_effect]
      have info := probe std p.rx.flags p.f p.trial
      generalize create r p.rx.flags = out at info ⊢
      rcases out with ⟨i,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some] at info ⊢
      rw [sequence,trial_effect info]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [← Flow.Linear.runs_iff]
      exact (validate_iff (p := p) (r := u) (t := t)).trans
        ⟨fun yes => ⟨rfl,rfl,yes⟩,fun hit => hit.2.2⟩

/-- A failed [[Set]] can fool the helper only for the original value. -/
theorem same_trial {r} (std : Standard r) (codes : Text) (f : Flag) :
    let (i,t) := create r codes
    let old := Datum.flag (codes.contains f.unit)
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (trial i f old) t)
      (Flow.VM.start (.done ⟨old,false,old,true,old⟩) t) ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (strict i f old) t)
      (Flow.VM.start (.done .typeError) t) := by
  have proof := probe std codes f (.flag (codes.contains f.unit))
  generalize create r codes = pair at proof ⊢
  rcases pair with ⟨i,t⟩
  dsimp only at proof ⊢
  rw [(Harness.same_iff _ _).mpr rfl] at proof
  exact ⟨Flow.Linear.trace_iff.mpr (trial_effect proof),strict_error proof⟩

def Complete (p : Program) :=
  ∀ r, Standard r → Trace p r (create r p.rx.flags).2

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · intro all
    obtain ⟨valid,present,seen,value,_⟩ := (trace_iff RegexpFlagAccess.standard).mp
      (all _ RegexpFlagAccess.standard)
    obtain ⟨body,codes⟩ := legal_iff.mp valid
    refine ⟨body,codes,RegexpFlagAccess.standard,?_,?_⟩
    · rw [StringFlags.native,present]
      rfl
    intro r std
    have fresh := StringFlags.fresh r p.rx.flags
    refine ⟨fresh.1,fresh.2.1,fresh.2.2.1,?_,value⟩
    rw [← seen]
    exact probe std _ _ _
  rintro ⟨body,codes,_,present,all⟩ r std
  have got := all r std
  rw [StringFlags.native] at present
  apply (trace_iff std).mpr
  generalize create r p.rx.flags = out at got ⊢
  rcases out with ⟨i,u⟩
  exact ⟨legal_iff.mpr ⟨body,codes⟩,present.symm,got.2.2.2.1.compared,got.2.2.2.2,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegexpTermScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegexpFlagWrite.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegexpFlagWrite.WriteFlow
