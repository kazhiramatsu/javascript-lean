import Test262RegExpMatchPoisonReturn
import Test262RegExpMatchErrorRun

/-! Two derivations share the final heap. The actual @@matchAll call
succeeds with the original flags. An additional, independent ordinary
read of the returned matcher's own flag on that heap would throw.
This diagnostic read is never committed to the Script state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchPoison
open Objects
open RegExpMatch
open RegExpFlags (Flag)
open StringScripts (World State getter)
open Values (Text)

structure Program where
  source : Literal
  produce : Return
  subject : Text
  expectsThrow : Bool
  deriving Lean.ToExpr

def begin (p : Program) := withFunction p.source.pattern p.source.realm p.produce

def dormant (site : Site Return) (h : World) (i : ObjectId) (f : Flag) : Option World := do
  let (.throwValue e,t) ← get (site.ops construct).species.getter h i f.key (.object i) 3
    | none
  StringIterationError.matchesError true t (.throwValue e)

def Dormant (site : Site Return) (h : World) (i : ObjectId) (f : Flag) :=
  ∃ e t u, Get (site.ops construct).species.getter h i f.key (.object i) 3
    (.throwValue e,t) ∧ StringIterationError.Observed true t (.throwValue e) u

theorem would_throw (ok : dormant site h i f = some t) : Dormant site h i f := by
  obtain ⟨⟨c,w⟩,read,last⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | normal => cases last
  | throwValue e => exact ⟨e,w,t,get_iff.mpr read,StringIterationError.observed last⟩

def normal (p : Program) (site : Site Return) (r : RegExpMatchAll.Result) (h : World) :=
  (((decide (r.observed = p.source.flags) &&
    decide (r.matcher.pattern = some p.produce.literal.pattern.source)) &&
    decide (r.matcher.flags = some p.produce.literal.flags)) &&
    (dormant site h r.matcher.id p.produce.flag).isSome) && !p.expectsThrow

def execute (p : Program) : Option Bool := do
  let site ← begin p
  let (.normal r,h) ← site.execute construct (.primitive (.text p.subject)) | none
  return normal p site r h

def check (p : Program) :=
  (p.source.valid && p.produce.literal.valid) && (execute p).getD false

structure Recorded (p : Program) (site : Site Return) (r : RegExpMatchAll.Result) (h : World) :
    Prop where
  flags : r.observed = p.source.flags
  global : r.request.global = p.source.flags.contains 103
  unicode : r.request.unicode = (p.source.flags.contains 117 || p.source.flags.contains 118)
  pattern : r.matcher.pattern = some p.produce.literal.pattern.source
  literal : r.matcher.flags = some p.produce.literal.flags
  poison : Dormant site h r.matcher.id p.produce.flag
  accepted : p.expectsThrow = false

theorem recorded (ok : normal p site r h = true) : Recorded p site r h := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨g,j⟩ := Bool.and_eq_true_iff.mp e
  have same := of_decide_eq_true g
  refine ⟨same,?_,?_,of_decide_eq_true j,of_decide_eq_true f,?_,by simpa using b⟩
  · rw [← same];rfl
  · rw [← same];rfl
  · cases hit : dormant site h r.matcher.id p.produce.flag with
    | none => rw [hit] at d;cases d
    | some => exact would_throw hit

def Verified (p : Program) :=
  p.source.valid = true ∧ p.produce.literal.valid = true ∧ ∃ site r h, begin p = some site ∧
    site.Executed construct (.primitive (.text p.subject)) (.normal r,h) ∧ Recorded p site r h

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨source,literal⟩ := Bool.and_eq_true_iff.mp valid
  refine ⟨source,literal,?_⟩
  cases hit : execute p with
  | none => rw [hit] at ran;cases ran
  | some yes =>
    rw [hit] at ran
    unfold execute at hit
    generalize begin p = opt at hit
    obtain ⟨site,start,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨c,h⟩,step,rest⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | typeError | throwValue => cases rest
    | normal r =>
      cases rest
      exact ⟨site,r,h,start,Site.executed step,recorded ran⟩

end JsProof.Test262.RegExpMatchPoison
