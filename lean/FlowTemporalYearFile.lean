import FlowTemporalYearProgram
import FlowCounterChecks

/-!
The source-bound profile retains the API membership checks, independent
calendar verification for every year, and the fully linked execution in
each allowed live realm. An inhabited realm prevents a vacuous contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def row (p : TemporalYear.Program) (y : Nat) : Flow.Counter.Code Env Unit :=
  Flow.Counter.seq (Flow.Counter.ensure (p.calendar.valid p.kind y))
    (Flow.Counter.ensure (decide (Series.read p.calendar y p.property = p.expected.eval y)))

theorem row_iff : Flow.Counter.Trace (row p y) e () f ↔ p.test y = true ∧ e = f := by
  rw [row,Flow.Counter.seq_iff,TemporalYear.Program.test,Bool.and_eq_true]
  constructor
  · rintro ⟨_,first,last⟩
    obtain ⟨ok,rfl⟩ := Flow.Counter.ensure_iff.mp first
    obtain ⟨agreed,eq⟩ := Flow.Counter.ensure_iff.mp last
    exact ⟨⟨ok,agreed⟩,eq⟩
  · rintro ⟨⟨ok,agree⟩,eq⟩
    exact ⟨_,Flow.Counter.ensure_iff.mpr ⟨ok,rfl⟩,Flow.Counter.ensure_iff.mpr ⟨agree,eq⟩⟩

def Interval (p : TemporalYear.Program) : Prop :=
  Flow.Counter.Trace (Flow.Counter.checks (row p) p.start (p.stop-p.start))
    ⟨{},[]⟩ () ⟨{},[]⟩

theorem interval_iff (entered : p.start < p.stop) :
    Interval p ↔ ∀ y, p.start ≤ y → y < p.stop →
      p.calendar.valid p.kind y = true ∧ Series.read p.calendar y p.property = p.expected.eval y := by
  rw [Interval,Flow.Counter.interval (test := p.test) row_iff (Nat.le_of_lt entered)]
  constructor
  · intro all y low high
    have h := all y low high
    rw [TemporalYear.Program.test,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h
  · intro all y low high
    rw [TemporalYear.Program.test,Bool.and_eq_true,decide_eq_true_eq]
    exact all y low high

structure File (strict : Bool) (p : TemporalYear.Program) : Prop where
  listed : p.target.Listed
  getter : p.property.name ∈ TemporalAPI.getters p.kind.family.name
  entered : p.start < p.stop
  interval : Interval p
  execute : ∀ (S : Type) (r : TemporalYear.Realm) (w : World S) (o : Object),
    Live r p w → o.own (key "year") = none → o.extensible = true →
      ∃ n env t, Realized strict p r w o n env t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · intro ok
    exact ⟨ok.listed,ok.getter,ok.entered,(interval_iff ok.entered).mp ok.interval,
      fun _ _ _ _ live fresh ext => (real_iff live).mp (ok.execute _ _ _ _ live fresh ext)⟩
  · intro ok
    exact ⟨ok.listed,ok.getter,ok.entered,(interval_iff ok.entered).mpr ok.every,
      fun _ _ _ _ live fresh ext => (real_iff live).mpr (ok.execute _ _ _ _ live fresh ext)⟩

theorem realized (ok : File strict p) :
    ∃ n env t, Realized strict p Example.realm (Example.world p) {} n env t ∧
      ∀ era call, Flow.Counter.Trace (program strict Example.realm p era call n)
        (⟨{},[]⟩,Example.world p) () (env,t) := by
  obtain ⟨_,_,_,run⟩ := ok.execute _ _ _ {} (Example.live p) rfl rfl
  exact ⟨_,_,_,run,fun era call => trace_program era call run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalYear.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : TemporalYear.Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TemporalYear.pass raw comment tokens parsed ok strict)

end JsProof.Test262.TemporalYearComposition
