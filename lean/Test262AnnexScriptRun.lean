import Test262AnnexScriptProjection

/-!
One non-strict Script runs either direct global commands or an anonymous wrapper with a global snapshot slot. The caller frame is released before the final probes. A saved ordinary function remains callable from a global capture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

structure Program where
  slot : Option Slot
  body : Code
  after : List Probe
  deriving Lean.ToExpr

def Program.home (p : Program) : Home := if p.slot.isSome then .caller else .global

def Program.rest (p : Program) : Code := p.after.map .assertion

def Program.count (p : Program) := claims p.body + p.after.length

/-- The diagnostic switch selects a final block, if or switch publication
whose value may escape as the additional Script completion. -/
def Program.switch (p : Program) : Bool := p.slot.isNone && terminal p.body false

def Program.resume (p : Program) (out : Outcome) : Outcome :=
  match p.slot with
  | none => out
  | some _ => (some .undef,{out.2 with locals := {}})

def Program.valid (p : Program) :=
  decide (Name.f ∈ AnnexEval.legacy p.body) &&
  decide (0 < p.count) && (p.slot.isSome || p.after.isEmpty)

theorem valid_iff {p : Program} : p.valid = true ↔
    Name.f ∈ AnnexEval.legacy p.body ∧ 0 < p.count ∧
      (p.slot.isSome = true ∨ p.after = []) := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,List.isEmpty_iff]
  exact and_assoc

def run (p : Program) : Option Outcome := do
  let s ← AnnexEval.setup p.slot
  let t ← AnnexEval.instantiate p.home false p.body s
  let body ← AnnexEval.run p.home p.body none t
  let (result,next) := p.resume body
  AnnexEval.run .global p.rest result next

structure Executed (policy : Policy) (p : Program) (s t : State) (body out : Outcome) : Prop where
  setup : AnnexEval.setup p.slot = some s
  initial : Instantiated p.home false p.body s t
  trace : Follows policy p.home p.body none t body
  checks : Trace .global p.rest (p.resume body).1 (p.resume body).2 out

def Runs (policy : Policy) (p : Program) (out : Outcome) := ∃ s t body, Executed policy p s t body out

theorem run_iff : run p = some out ↔ Runs standard p out := by
  constructor
  · intro yes
    obtain ⟨_,setup,ok⟩ := unpack yes
    obtain ⟨_,init,ok⟩ := unpack ok
    obtain ⟨_,body,post⟩ := unpack ok
    exact ⟨_,_,_,setup,AnnexEval.instantiate_iff.mp init,
      follows_iff.mpr (AnnexEval.run_iff.mp body),AnnexEval.run_iff.mp post⟩
  · rintro ⟨_,_,_,d⟩
    exact repack d.setup (repack (AnnexEval.instantiate_iff.mpr d.initial)
      (repack (AnnexEval.run_iff.mpr (follows_iff.mp d.trace)) (AnnexEval.run_iff.mpr d.checks)))

theorem unique (a : Runs standard p out) (b : Runs standard p other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem setup_hidden (start : AnnexEval.setup slot = some s) (home : Home) :
    AnnexBarrier.Cell home .f s none := by
  cases slot with
  | none => cases start; exact AnnexBarrier.fresh ..
  | some name =>
    cases name <;> cases start <;> cases home <;> exact ⟨rfl,rfl⟩

theorem claims_after (qs : List Probe) : claims (qs.map .assertion) = qs.length := by
  induction qs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,claims,AnnexEval.probes,ih,Nat.add_comm,List.length_cons]

theorem Executed.observed (done : Executed policy p s t body out) (valid : p.valid = true) :
    out.2.checked = p.count ∧ (final p.body).atCell p.home body.2 := by
  have prepared := setup_hidden done.setup p.home
  obtain ⟨num,wrote⟩ := done.trace.verified prepared done.initial (valid_iff.mp valid).1
  have h : (p.resume body).2.checked = body.2.checked := by
    unfold Program.resume
    cases p.slot <;> rfl
  have after := done.checks.count
  rw [h,num,AnnexEval.setup_count done.setup,Nat.zero_add,Program.rest,claims_after] at after
  exact ⟨after,wrote⟩

theorem checks_frame {qs : List Probe} (post : Trace .global (qs.map .assertion) prior s out) :
    out.2 = {s with checked := s.checked + qs.length} := by
  induction qs generalizing prior s with
  | nil => cases post; rfl
  | cons a qs ih =>
    cases post with
    | cons check rest =>
      cases check with
      | check compared =>
        rw [ih rest]
        dsimp only [List.length_cons]
        rw [Nat.succ_add]
        rfl

theorem Executed.environment (done : Executed policy p s t body out) :
    out.2.globals = body.2.globals ∧ out.2.functions = body.2.functions ∧
      out.2.returns = body.2.returns ∧ (p.slot.isSome = true → out.2.locals = {}) := by
  rw [checks_frame (qs := p.after) done.checks,Program.resume]
  cases p.slot with
  | none => exact ⟨rfl,rfl,rfl,fun h => nomatch h⟩
  | some => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem Executed.saved (done : Executed policy p s t body out) (kept : Saved body.2 i r) :
    Saved out.2 i r :=
  kept.frame done.environment.2.1 done.environment.2.2.1

theorem switch_iff {p : Program} : p.switch = true ↔
    p.slot = none ∧ terminal p.body false = true := by
  rw [Program.switch,Bool.and_eq_true,Option.isNone_iff_eq_none]

theorem Executed.global (done : Executed policy p s t body out)
    (valid : p.valid = true) (top : p.slot = none) : out = body := by
  have after : p.after = [] := by
    rcases (valid_iff.mp valid).2.2 with impossible | ok
    · rw [top] at impossible; cases impossible
    · exact ok
  have post := done.checks
  rw [Program.rest,after,Program.resume,top] at post
  cases post
  rfl

theorem Executed.agree (done : Executed standard p s t body out)
    (clean : p.switch = false) : Runs published p out := by
  cases top : p.slot with
  | none =>
    have h : p.home = .global := by rw [Program.home,top];rfl
    have safe : terminal p.body false = false := by
      rw [Program.switch,top] at clean; exact clean
    refine ⟨s,t,body,done.setup,done.initial,?_,done.checks⟩
    have trace := follows_iff.mp done.trace
    rw [h] at trace ⊢
    exact agreement trace _ (.inl rfl) safe
  | some slot =>
    obtain ⟨value,changed⟩ := done.trace.change published none
    refine ⟨s,t,(value,body.2),done.setup,done.initial,changed,?_⟩
    have resume : p.resume (value,body.2) = p.resume body := by rw [Program.resume,Program.resume,top]
    rw [resume]
    exact done.checks

theorem Executed.diagnose (done : Executed standard p s t body out)
    (valid : p.valid = true) (marked : p.switch = true) :
    ∃ i r, Runs published p (some (.object i),out.2) ∧ Saved out.2 i r := by
  obtain ⟨top,last⟩ := switch_iff.mp marked
  have h : p.home = .global := by rw [Program.home,top];rfl
  have trace := follows_iff.mp done.trace
  rw [h] at trace
  obtain ⟨i,r,alt,held⟩ := alternate_result trace last
  rw [done.global valid top]
  refine ⟨i,r,⟨s,t,(some (.object i),body.2),done.setup,done.initial,?_,?_⟩,held⟩
  · rw [h];exact alt
  · have after : p.after = [] := by
      rcases (valid_iff.mp valid).2.2 with impossible | ok
      · rw [top] at impossible; cases impossible
      · exact ok
    rw [Program.rest,after,Program.resume,top]
    exact .nil

end JsProof.Test262.AnnexScript
