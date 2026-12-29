import Test262AtomicTimeoutRead

/-!
Diagnostic only. Under the 2023 expiry rule a script checks all report text exactly when enough registrations are active. A positive notification count can fail before registration or after expiry, even when all ready increments have happened.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Diagnostic2023 (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic2023 strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Diagnostic2023 false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds true p = true) : Diagnostic2023 true (script true raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens true,parsed,run⟩

theorem replay {strict src} (ok : Diagnostic2023 strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


theorem Runs.result {p : Program} {inbox : List Emission} (ok : Runs strict p n)
    (plan : Admitted p.kind.ids p.kind.count m)
    (delivery : inbox.Perm (emitted p.kind m)) :
    (∃ obs, Witness p m inbox obs ∧ obs.verdict = .returned) ↔
      p.kind.amount ≤ m.active.length := by
  constructor
  · rintro ⟨obs,run,returned⟩
    rw [(ok.characterize _ _ plan delivery _).mp run.seen] at returned
    unfold outcome at returned
    split at returned
    · assumption
    · cases returned
  · intro enough
    exact ⟨_,ok.witness plan delivery,by rw [outcome,ite_eq_left enough]⟩

abbrev primary (k : Kind) (m : Schedule) := (emitted k m).map Prod.snd

theorem Runs.success {p : Program} (ok : Runs strict p n) :
    Witness p p.kind.full (emitted p.kind p.kind.full)
      ⟨.returned,n,primary p.kind p.kind.full,[]⟩ := by
  have enough : p.kind.amount ≤ p.kind.full.active.length := Nat.le_of_lt p.kind.bounds.1
  have run := ok.witness (full p.kind) (.refl _)
  rw [outcome,ite_eq_left enough] at run
  rw [ok.calls]
  exact run

theorem always_zero {p : Program} {inbox : List Emission} (ok : Runs strict p n)
    (zero : p.kind.amount = 0)
    (plan : Admitted p.kind.ids p.kind.count m)
    (delivery : inbox.Perm (emitted p.kind m)) :
    Witness p m inbox ⟨.returned,n,inbox.map Prod.snd,[]⟩ := by
  have run := ok.witness plan delivery
  have enough : p.kind.amount ≤ m.active.length := by rw [zero]; exact Nat.zero_le _
  rw [outcome,ite_eq_left enough] at run
  rw [ok.calls]
  exact run

theorem Runs.failure {p : Program} (ok : Runs strict p n) (positive : 0 < p.kind.amount)
    (plan : Admitted p.kind.ids p.kind.count m) (noneYet : m.active = []) :
    Witness p m (emitted p.kind m)
      ⟨.wrongCount 0 p.kind.amount,1,[],primary p.kind m⟩ := by
  have fail : ¬ p.kind.amount ≤ m.active.length := by rw [noneYet]; exact Nat.not_le_of_lt positive
  have zero : hits p.kind.count m.active = 0 := by
    rw [noneYet,p.kind.normalized,hits,Count.used,List.length_nil,Nat.min_zero]
  have run := ok.witness plan (.refl _)
  rw [outcome,ite_eq_right fail,zero] at run
  exact run

theorem Runs.distinct_failures {p : Program} (ok : Runs strict p n)
    (positive : 0 < p.kind.amount) :
    Witness p p.kind.missed (emitted p.kind p.kind.missed)
      ⟨.wrongCount 0 p.kind.amount,1,[],primary p.kind p.kind.missed⟩ ∧
    Witness p p.kind.already (emitted p.kind p.kind.already)
      ⟨.wrongCount 0 p.kind.amount,1,[],primary p.kind p.kind.already⟩ :=
  ⟨ok.failure positive (missed p.kind) rfl,ok.failure positive (already p.kind) rfl⟩

theorem Diagnostic2023.alternatives {strict src} (ok : Diagnostic2023 strict src) :
    ∃ ts p s n, LexedWith lex strict src ts ∧ parse ts = some p ∧ Spawned ts p s ∧
    Runs strict p n ∧ Witness p p.kind.full (emitted p.kind p.kind.full)
      ⟨.returned,n,primary p.kind p.kind.full,[]⟩ ∧
    (0 < p.kind.amount →
      Witness p p.kind.missed (emitted p.kind p.kind.missed)
        ⟨.wrongCount 0 p.kind.amount,1,[],primary p.kind p.kind.missed⟩ ∧
      Witness p p.kind.already (emitted p.kind p.kind.already)
        ⟨.wrongCount 0 p.kind.amount,1,[],primary p.kind p.kind.already⟩) := by
  obtain ⟨ts,p,n,surface,parsed,run⟩ := ok
  obtain ⟨s,spawned⟩ := consumed parsed
  exact ⟨ts,p,s,n,surface,parsed,spawned,run,run.success,run.distinct_failures⟩

end JsProof.Test262.AtomicTimeout
