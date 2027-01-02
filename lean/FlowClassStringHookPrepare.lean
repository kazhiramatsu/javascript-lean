import FlowClassStringHookInstall

/-! Global protocols query @@match before the method. Search must
    report absence, not exhaustion of the prototype walk. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHook.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode allocate get fire fires)
open RegExpMatch (Lookup)
open RegExpMatch.AccessFlow (checked check_effect)

def room (p : Program) : Code Unit :=
  if p.method.global then
    (Flow.OrdinaryAccess.lookup 23 StringScripts.matchKey 3).bind fun hit =>
      expectTrue hit.isNone
  else .done ()

theorem room_iff {p h t} : Runs machine (room p) h () t ↔
    (p.method.global = true → Search h 23 StringScripts.matchKey 3 none) ∧ t = h := by
  rw [room]
  cases p.method.global with
  | false =>
    exact ⟨fun ran => by cases ran; exact ⟨fun no => (by cases no),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | true =>
    rw [ite_eq_left rfl,Runs.bind_iff]
    constructor
    · rintro ⟨hit,_,found,next⟩
      obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp next
      obtain ⟨yes,rfl⟩ := Flow.OrdinaryAccess.unchanged.mp found
      cases hit with
      | some => cases ok
      | none => exact ⟨fun _ => search_iff.mpr yes,rfl⟩
    rintro ⟨seen,rfl⟩
    exact ⟨none,_,Flow.OrdinaryAccess.unchanged.mpr ⟨search_iff.mp (seen rfl),rfl⟩,
      (Confirms.test ..).run.mpr ⟨rfl,rfl⟩⟩

def audit (p : Program) : Code Unit :=
  .read fun h => Flow.Linear.fetch (h.node 23) fun o =>
    (expectTrue (decide (o.own (property p.method) = some p.body.descriptor))).bind fun _ =>
    (expectTrue (decide (h.extra.count "call" = 0))).bind fun _ => room p

theorem audit_iff {p h t} : Runs machine (audit p) h () t ↔
    (Own p h ∧ h.extra.count "call" = 0 ∧
      (p.method.global = true → Search h 23 StringScripts.matchKey 3 none)) ∧ t = h := by
  rw [audit,Runs.read_iff]
  rw [Flow.Linear.fetch.eq_def]
  cases hit : h.node 23 with
  | none =>
    refine ⟨fun ran => (by cases ran),?_⟩
    rintro ⟨⟨⟨_,eq,_⟩,_⟩,_⟩
    rw [hit] at eq
    cases eq
  | some o =>
    dsimp only
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,next⟩
      obtain ⟨a,rfl⟩ := (Confirms.test ..).run.mp first
      obtain ⟨_,_,second,rest⟩ := Runs.bind_iff.mp next
      obtain ⟨b,rfl⟩ := (Confirms.test ..).run.mp second
      obtain ⟨seen,rfl⟩ := room_iff.mp rest
      exact ⟨⟨⟨o,hit,of_decide_eq_true a⟩,of_decide_eq_true b,seen⟩,rfl⟩
    rintro ⟨⟨⟨_,eq,own⟩,zero,seen⟩,rfl⟩
    cases Option.some.inj (eq.symm.trans hit)
    exact ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true own,rfl⟩,
      .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true zero,rfl⟩)
        (room_iff.mpr ⟨seen,rfl⟩)⟩

def preparePlan (p : Program) : Code Unit :=
  (provision p.body).bind fun _ => (setup p).bind fun _ => audit p

theorem prepared_iff {p h} : Runs machine (preparePlan p) StringScripts.initial () h ↔ Ready p h := by
  rw [preparePlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,next⟩
    rw [Flow.Linear.runs_iff,provisioned] at first
    cases first
    obtain ⟨_,_,built,ok⟩ := Runs.bind_iff.mp next
    obtain ⟨after,rfl⟩ := audit_iff.mp ok
    exact ⟨setup_iff.mp built,after⟩
  rintro ⟨built,ok⟩
  exact ⟨_,_,Flow.Linear.runs_iff.mpr (provisioned _),
    .bind (setup_iff.mpr built) (audit_iff.mpr ⟨ok,rfl⟩)⟩

end JsProof.Test262.StringHook.HookFlow
