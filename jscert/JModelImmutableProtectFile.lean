import JModelImmutableProtectStep

/-!
Generate the observation list from the view, the retained source and
the actual logs. Check script assertions only against that list. Reentry
runs three independent length conversions, including the detaching one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableProtectFile
open Test262 Test262.BufferProtect Objects.Buffers Objects.Buffers.Lock
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open ImmutableMachine (ask query put update)
open ImmutableProtectStep

variable {p : BufferProtect.Program} {os : List Sample} {strict : Bool}

inductive Path (n k : Nat) : Task → List Sample → Prop where
  | query {x y z} :
      Ends (ask observe) (raw n) (.read false) (raw n) →
      Ends (ImmutableTransfer.run .immutable (raw n) sameLength)
        ([] : Log) ⟨empty,.ok (held n)⟩ [] →
      Ends (ask observe) (held n) (.read true) (held n) →
      Ends (put detach) empty () empty →
      Ends (ask observe) empty (.read false) empty →
      Path n k (.query x y z) [.read false,.read true,.read false]
  | denied {a called} :
      Ends (ImmutableTransfer.run .immutable (raw n) sameLength)
        ([] : Log) ⟨empty,.ok (held n)⟩ [] →
      Ends (request a (held n) (first a)) [] ⟨held n,.error (reason a)⟩ [] →
      Ends (request a (held n) (hook k false)) [] ⟨held n,.error (reason a)⟩ (expected a) →
      Path n k (.denied a called)
        [.caught (reason a) (held n) [],.caught (reason a) (held n) (expected a)]
  | reentry :
      Ends (put detach) (raw n) () empty →
      Ends (ImmutableTransfer.run .immutable (raw n) sameLength)
        ([] : Log) ⟨empty,.ok (held n)⟩ [] →
      Ends (ImmutableTransfer.run .immutable empty (hook k false))
        [] ⟨empty,.error .detached⟩ [.valueOf] →
      Ends (ImmutableTransfer.run .immutable (held n) (hook k false))
        [] ⟨held n,.error .immutable⟩ [.valueOf] →
      Ends (ImmutableTransfer.run .immutable (raw n) (hook k true))
        [] ⟨empty,.error .detached⟩ [.valueOf,.detach] →
      Path n k .reentry [.caught .detached empty [.valueOf],.caught .immutable (held n) [.valueOf],
        .caught .detached empty [.valueOf,.detach]]

theorem trace (sizes : p.size ≤ 65536 ∧ p.arg ≤ 65536) :
    Path p.size p.arg p.task os ↔ os = p.transcript := by
  obtain ⟨task,n,k⟩ := p
  change n ≤ _ ∧ k ≤ _ at sizes
  change Path n k task os ↔ _
  constructor
  · intro path
    cases path <;> rfl
  · rintro rfl
    have moved := (built sizes.1).2
    cases task with
    | query =>
      exact .query (query.mpr ⟨rfl,rfl⟩) moved (query.mpr ⟨rfl,rfl⟩)
        (update.mpr rfl) (query.mpr ⟨rfl,rfl⟩)
    | denied =>
      exact .denied moved (rejects sizes.2).1 (rejects sizes.2).2
    | reentry =>
      have r := reenter n sizes.2
      exact .reentry (update.mpr rfl) moved r.1 r.2.1 r.2.2

def Evidence (p : BufferProtect.Program) (os : List Sample) :=
  (p.size ≤ 65536 ∧ p.arg ≤ 65536) ∧
  Ends (ask fun n => Slots.create false n none) p.size (.array p.size none) p.size ∧
  Path p.size p.arg p.task os ∧ tests p.task os = true

theorem evidence_iff : Evidence p os ↔ BufferProtect.Runs strict p os := by
  constructor
  · rintro ⟨limits,_,path,ok⟩
    have matchList := (trace limits).mp path
    rw [matchList] at ok
    exact ⟨limits,matchList,(tests_iff p).mp ok⟩
  · intro h
    exact ⟨h.limits,(built h.limits.1).1,(trace h.limits).mpr h.transcript,
      h.transcript.symm ▸ (tests_iff p).mpr h.asserted⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {profile : Profile} {src : String} :
    BufferProtect.Verified profile strict src ↔ Accepted sys s BufferProtect.lex BufferProtect.parse
      strict src (fun p => p.profile = profile ∧ ∃ os, Evidence p os) :=
  ImmutableMachine.source (run := BufferProtect.Runs strict)
    (pick := BufferProtect.Program.profile) evidence_iff

end JsProof.JSCert.Registered.ImmutableProtectFile
