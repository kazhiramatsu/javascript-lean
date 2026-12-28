import Test262AsyncGeneratorQueueObserverRules

/-!
Job order and observer behavior for chained generator requests. A continuation can resume only on its own request and an observer can consume only its own reply.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorQueue
open Async (Outcome unitResult)

open AsyncEdge (guard_true bind_some allowed)

inductive Reaction (fresh : Nat) (s : Actor) : Job → Actor → Effects → Prop
  | resume {id r link rest operand k t child effects} :
      s.port = .active id link rest (.pause operand k) →
      AsyncGeneratorQueue.resume id k r = t →
      Emission fresh id t.command child effects →
      Reaction fresh s (.resume id,r)
        ⟨.active id link rest t.command,{s.log with
          waits := s.log.waits+1
          caught := s.log.caught ++ t.caught.toList}⟩ effects
  | response {id child link rest c got actor effects} :
      s.port = .active id link rest (.answer c got) →
      Observe fresh id child s.log c link rest got actor effects →
      Reaction fresh s (.client id child,got.result id) actor effects
  | finish {child last r actor effects} : 0 < s.log.pending →
      Terminal s child last r actor effects →
      Reaction fresh s (.finish child last,r) actor effects

variable {p : Program} {f : Nat} {s t : Actor} {job : Job} {ops : Effects}

theorem reaction_iff : advance f s job = some (t,ops) ↔ Reaction f s job t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := job
    cases tag with
    | resume id =>
      rw [advance] at h
      cases eq : s.port with
      | idle => rw [eq] at h; cases h
      | active request link rest cmd =>
        cases cmd with
        | answer => rw [eq] at h; cases h
        | pause source k =>
          rw [eq] at h
          obtain ⟨_,ok,last⟩ := bind_some h
          have same := guard_true ok
          subst request
          cases Option.some.inj last
          exact .resume eq rfl (emitted _ _ _)
    | client id child =>
      rw [advance] at h
      cases eq : s.port with
      | idle => rw [eq] at h; cases h
      | active request link rest cmd =>
        cases cmd with
        | pause => rw [eq] at h; cases h
        | answer c got =>
          rw [eq] at h
          obtain ⟨_,ok,next⟩ := bind_some h
          obtain ⟨_,ok',last⟩ := bind_some next
          have same := guard_true ok
          have outcome := guard_true ok'
          subst request r
          exact .response eq (observe_iff.mp (Option.some.inj last))
    | finish child last =>
      rw [advance] at h
      obtain ⟨_,ok,last⟩ := bind_some h
      exact .finish (guard_true ok) (terminal_iff.mp (Option.some.inj last))
  · intro h
    cases h with
    | resume eq back sent =>
      cases back
      obtain ⟨_,rfl⟩ := sent.result
      rw [advance,eq]
      dsimp only
      rw [allowed rfl]
      rfl
    | response eq seen =>
      rw [advance,eq]
      dsimp only
      rw [allowed rfl,allowed rfl,observe_iff.mpr seen]
      rfl
    | finish pending outcome =>
      rw [advance,allowed pending,terminal_iff.mpr outcome]
      rfl

theorem quiet_iff {port} : Port.quiet port = true ↔ ∃ c, port = .idle c := by
  cases port with
  | idle c => exact ⟨fun _ => ⟨c,rfl⟩, fun _ => rfl⟩
  | active id link rest command =>
    constructor
    · intro h
      cases h
    · rintro ⟨_,h⟩
      cases h

def rules (p : Program) : PromiseSpec.Client Tag Actor where
  start := Initial p
  react := Reaction
  accept actor := (∃ c, actor.port = .idle c) ∧ actor.log.checks = true ∧
    (∀ x ∈ actor.log.caught, x = Async.Value.object 0) ∧
    actor.log.pending = 0 ∧ actor.log.reports = [Async.undef]

theorem implements (p : Program) : PromiseSpec.Implements p.engine (rules p) := by
  refine ⟨?_,fun _ _ _ _ _ => reaction_iff,?_⟩
  · intro a ops
    change some p.launch = some (a,ops) ↔ Initial p a ops
    rw [Option.some.injEq,initial_iff]
  · intro actor
    change actor.accept = true ↔ _
    simp only [Actor.accept,Bool.and_eq_true,verified_iff,quiet_iff,decide_eq_true_iff,and_assoc]
    rfl

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨_,accepted⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨_,_,_,lex,parsed,accepted⟩

end JsProof.Test262.AsyncGeneratorQueue
