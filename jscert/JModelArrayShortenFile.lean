import JModelSeries
import JModelArrayShortenSchedule
import FlowClassToPrimitiveExotic

/-!
The source assertions compare every index of the row produced by
executing the cached schedule. No bound from the positive checker is
assumed of the declarative judgment. Costs are read off the schedule.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ShortenMove
open Objects Test262
open ArrayShorten (Memory initial ops conversion shorter Fixture Trial plan request Matches)
open CountedLoop (value)
variable {s : Fixture} {t : Trial} {p : ArrayShorten.Program}

def Converts (s : Fixture) (t : Trial) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Coercion.fromObject (Flow.Coercion.methods (conversion s)) 0 1
      (some .number)) (initial s t))
    (Flow.VM.start (.done (.normal (value s.start))) (shorter s (initial s t)))

theorem converts_iff : Converts s t ↔ Conversion.Exotic.FromObject (conversion s) 0
    (initial s t) 1 (some .number) (.normal (value s.start),shorter s (initial s t)) :=
  (Flow.Effect.Implements.trace (Flow.Coercion.fromObject_iff
    (Flow.Coercion.models Flow.Linear.machine (conversion s)) _ _ _)).trans
      Conversion.Exotic.fromObject_iff

theorem truncation (ok : Converts s t) : ∃ u,
    Conversion.Exotic.FromObject (conversion s) 0 (initial s t) 1 (some .number)
      (.normal (value s.start),u) ∧ u.extra.size = s.short ∧
    (∀ i, i < s.short → u.extra.own i = (initial s t).extra.own i) ∧
    (∀ i, s.short ≤ i → u.extra.own i = none ∧
      u.extra.find i = Arrays.Shorten.cell (t.parent s) i) :=
  ⟨_,converts_iff.mp ok,rfl,fun _ lt => Arrays.Shorten.kept lt,
    fun _ ge => Arrays.Shorten.inherited ge⟩

def Executed (s : Fixture) (t : Trial) :=
  t.Prepared s (t.expectedRow s) ∧ Converts s t ∧
    RangeWalk.Ready (ops s) (initial s t) (request t) (plan s t) (shorter s (initial s t)) ∧
    RangeWalk.Run (ops s) (shorter s (initial s t)) (plan s t).script (.normal (),finish s t) ∧
    Matches (finish s t).extra (t.expectedRow s)

theorem complete (ok : Executed s t) :
    ArrayRange.Executes (ops s) (initial s t) (request t)
      (.normal (.object 0),finish s t) (plan s t).work := by
  rw [← ArrayRange.work_exact]
  exact .ready (RangeWalk.ready_iff.mp ok.2.2.1) (RangeWalk.run_iff.mp ok.2.2.2.1)

theorem trial_iff (bounds : s.Valid) : Executed s t ↔ ArrayShorten.PassedTrial s t := by
  constructor
  · intro ok
    exact ⟨ok.1,converts_iff.mp ok.2.1,RangeWalk.ready_iff.mp ok.2.2.1,
      _,complete ok,ok.2.2.2.2⟩
  · intro passed
    obtain ⟨h,used,agrees⟩ := passed.returned
    obtain ⟨_,_,ready,_,steps,_⟩ := ArrayRange.success used
    cases Option.some.inj (ready.symm.trans passed.cached)
    have whole := run bounds t
    cases steps.deterministic (RangeWalk.run_iff.mp whole)
    exact ⟨passed.expected,converts_iff.mpr passed.callback,RangeWalk.ready_iff.mpr passed.cached,
      whole,agrees⟩

theorem budget (ok : Executed s t) (limit : Nat) {out : Objects.Completion Objects.Value}
    {final : Memory} :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (Flow.RangeSchedule.invoke (ArrayMethods.range (ops s)) (request t) limit)
        (initial s t))
      (Flow.VM.start (.done out) final) ↔
        (plan s t).work ≤ limit ∧ out = .normal (.object 0) ∧ final = finish s t := by
  rw [ArrayMethods.range_iff]
  constructor
  · rintro ⟨_,exec,bounded⟩
    have same := exec.deterministic (complete ok)
    cases same
    obtain ⟨_,_,ready,_,_,rfl⟩ := ArrayRange.success exec
    cases Option.some.inj (ready.symm.trans (RangeWalk.ready_iff.mp ok.2.2.1))
    rw [ArrayRange.work_exact] at bounded
    exact ⟨bounded,rfl,rfl⟩
  · rintro ⟨room,rfl,rfl⟩
    exact ⟨_,complete ok,room⟩

def Checked (p : ArrayShorten.Program) :=
  p.setup.Valid ∧
  Arrays.Shorten.Built p.setup.count p.setup.count (Arrays.Shorten.seed p.setup.size) ∧
  CountedLoop.compare p.setup.count p.setup.count = false ∧ ∀ t ∈ p.trials, Executed p.setup t

theorem checked_iff : Checked p ↔ ArrayShorten.Passed p :=
  and_congr_right fun bounds => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => trial_iff bounds

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {strict : Bool} {src : String} :
    ArrayShorten.Pass strict src ↔
      Accepted sys s ArrayShorten.lexAll ArrayShorten.parse strict src Checked :=
  Series.file fun _ => checked_iff.symm

end JsProof.JSCert.Registered.ShortenMove
