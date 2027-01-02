import FlowClassRegExpBirthProbe

/-! Re-resolve the global cell at every observation. Only the internal
    slot at the allocated identity can affect the getter result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBirth.BirthFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringFlags (Realm Scope)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext (Literal)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpKind (initial)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def observe (scope : Scope) (name : String) (i : ObjectId) (q : Probe) : Code Unit :=
  (RegExpMatch.AccessFlow.check (lookup name i)).bind fun _ => flagValue scope i q

theorem observe_iff (d : Declared initial b.name r) (c : Created r b v)
    {scope} (slot : StringFlags.original scope v.id = some v.parsed.flags) {q t} :
    Runs machine (observe scope b.name v.id q) v.realm.heap () t ↔
    Read b v q ∧ t = v.realm.heap := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,bound,last⟩
    obtain ⟨hit,rfl⟩ := (RegExpMatch.AccessFlow.check_effect ..).run.mp bound
    obtain ⟨ok,eq⟩ := (flag_run d c slot).mp last
    have called := StringFlags.flag c.slot q.property (finds d c q.property)
    rw [c.flags,ok] at called
    exact ⟨⟨checked.mp hit,ok,called⟩,eq⟩
  rintro ⟨seen,eq⟩
  exact ⟨(),_,(RegExpMatch.AccessFlow.check_effect ..).run.mpr
    ⟨checked.mpr seen.variableRead,rfl⟩,(flag_run d c slot).mpr ⟨seen.original,eq⟩⟩

theorem series_iff (d : Declared initial b.name r) (c : Created r b v)
    {scope} (slot : StringFlags.original scope v.id = some v.parsed.flags) {qs t} :
    Runs machine (Flow.Series.compile (observe scope b.name v.id) qs) v.realm.heap () t ↔
    Reads b v qs ∧ t = v.realm.heap := by
  induction qs with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨.done,eq.symm⟩,fun a => a.2.symm⟩
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,more⟩
      obtain ⟨first,rfl⟩ := (observe_iff d c slot).mp one
      obtain ⟨tail,eq⟩ := ih.mp more
      exact ⟨.next first tail,eq⟩
    rintro ⟨seen,eq⟩
    cases seen with | next a rest =>
    exact ⟨_,(observe_iff d c slot).mpr ⟨a,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

def flagsPlan (b : Binding) (qs : List Probe) : Plan Unit :=
  (reserve b.name).bind fun _ => (make b).bind fun pair =>
    .read fun r => heapCell.embed (Flow.Series.compile (observe r.scope b.name pair.2) qs)

theorem flags_iff {b qs} : (∃ t, Runs machine (flagsPlan b qs) initial () t) ↔
    ∃ v, Flagged b qs v := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,r,decl,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨⟨p,i⟩,u,init,last⟩ := Runs.bind_iff.mp next
    obtain ⟨_,reads,_⟩ := heapCell.frame.mp (Runs.read_iff.mp last)
    have c := created (make_iff.mp init)
    have d := reserved.mp decl
    exact ⟨_,r,d,c,((series_iff d c c.slot).mp reads).1⟩
  rintro ⟨v,r,d,c,seen⟩
  have init : Runs machine (make b) r (v.parsed,v.id) (replay r.scope b v) :=
    rebuild c r.scope
  have slot := (created (make_iff.mp init)).slot
  refine ⟨_,.bind (reserved.mpr d) (.bind init
    (Runs.read_iff.mpr (heapCell.frame.mpr ⟨v.realm.heap,?_,rfl⟩)))⟩
  exact (series_iff d c slot).mpr ⟨seen,rfl⟩

end JsProof.Test262.RegExpBirth.BirthFlow
