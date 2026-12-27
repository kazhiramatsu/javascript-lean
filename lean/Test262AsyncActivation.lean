import Test262AsyncActivationOrder
import Test262AsyncActivationRead

/-!
Source obligations for ordinary, async, mapped-sloppy and helper-sloppy
clients. Keep the unhandled Promise constructor failure on a separate
diagnostic path even though its synchronous assertion passes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
def check (profile : Profile) (strict : Bool) (p : Program) : Bool :=
  decide (p.profile = profile) && profile.admits strict &&
    (driver (p.client strict)).check (p.client strict).jobs.length

def checkBoth (profile : Profile) (p : Program) : Bool :=
  check profile false p && check profile true p

structure Verified (profile : Profile) (strict : Bool) (p : Program) : Prop where
  role : p.profile = profile
  mode : profile.admits strict = true
  executes : (driver (p.client strict)).Passes

theorem verified_iff {profile strict p} :
    check profile strict p = true ↔ Verified profile strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,check_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1⟩,fun h =>
    ⟨⟨h.role,h.mode⟩,h.executes,Nat.le_refl _⟩⟩

def Pass (profile : Profile) (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified profile strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {profile strict}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check profile strict p = true) : Pass profile strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,verified_iff.mp ok⟩

theorem both {src header body : String} {ts : Tokens} {p : Program} {profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : checkBoth profile p = true) (strict : Bool) : Pass profile strict (script strict src) := by
  rw [checkBoth,Bool.and_eq_true] at ok
  cases strict with
  | false => exact pass bind comment tokens read ok.1
  | true => exact pass bind comment tokens read ok.2

theorem Pass.replay {profile strict source} (h : Pass profile strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      check profile strict p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,verified_iff.mpr ok⟩

theorem Verified.writes {profile strict w}
    (ok : Verified profile strict (.arguments w)) :
    w.readParameter strict = num w.expectedParameter ∧
    w.readIndex strict = num w.expectedIndex ∧
    (w.invoke strict).finalFrame.Bound (w.mapped strict) (num w.parameter)
      (num w.expectedIndex) := by
  obtain ⟨a,b⟩ := (argument_passes w strict).mp ok.executes
  have h := w.prefix strict
  dsimp only at h
  rw [ite_eq_left a] at h
  exact ⟨a,b,b ▸ h.2.1⟩

theorem Verified.before_body {profile strict}
    (ok : Verified profile strict .expectRejection) (old : V) :
    profile = .reaction ∧
    evaluate .parameter old = some ⟨old,[.capability,.initialize,.invoke (.primitive .null),
      .reject typeError],(Program.client strict .expectRejection).returned⟩ ∧
    (Program.client strict .expectRejection).returned = .rejected typeError ∧
    (Program.client strict .expectRejection).jobs = [(.expectRejection,.rejected typeError)] :=
  ⟨ok.role.symm,parameter_fails strict old⟩

theorem Pass.execution {profile strict source} (h : Pass profile strict source) :
    ∃ ts p s t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      p.profile = profile ∧ profile.admits strict = true ∧
      let c := p.client strict
      Complete c s t ∧ AsyncEdge.Execution (driver c) s c.jobs t ∧
      (∃ added, c.jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      t.data = c.goal ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      ∀ fuel, (driver c).run fuel = some t ↔ c.jobs.length ≤ fuel := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  let c := p.client strict
  obtain ⟨s,t,h⟩ := complete c
  have valid := (passes_iff c).mp ok.executes
  have ex : AsyncEdge.Execution (driver c) s c.jobs t := ⟨h.launch,h.jobs,h.valid.mpr valid⟩
  exact ⟨ts,p,s,t,lex,read,ok.role,ok.mode,h,ex,ex.queue,h.finalData.trans valid.1,
    h.jobs.empty,ex.accepted.2,h.budget⟩

/-- The observer and failure are both mandatory. This separate goal
does not grant a normal passing certificate. -/
def Diagnostic (strict : Bool) (source : String) : Prop :=
  ∃ ts s t, LexedWith lexAll strict source ts ∧ parseFault ts = some true ∧
    parse ts = none ∧ reportFault true = some orphan ∧ Complete orphan s t ∧ s.data.checks = [true] ∧
    s.tasks.queue = [] ∧ t.tasks.lookup 0 = some (.settled (.rejected typeError)) ∧
    t.tasks.unhandled = [0] ∧ (driver orphan).accept t.data = true ∧
    (∀ fuel, (driver orphan).run fuel = some t) ∧ ¬ (driver orphan).Passes

theorem diagnostic {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parseFault ts = some true)
    (outside : parse ts = none) (strict : Bool) : Diagnostic strict (script strict src) := by
  obtain ⟨s,t,h⟩ := observed_but_unhandled
  exact ⟨ts,s,t,lexedWith lexAll bind comment tokens strict,read,outside,(from_body true).1,h⟩

end JsProof.Test262.AsyncActivation
