import Test262TemporalMonthOverflowInvoke

/-!
Both assertions run in the same heap. Evaluate the second method reference before the nested negated call. Preserve the original duration and first receiver through both caught errors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthOverflow
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.MonthOverflow (Fails fails failed)
open TemporalTypes (negateDuration CreatedDuration createDuration)
open TemporalInvalid (Realm Site Ready New)
open TemporalShiftError (Env Context Held Defined make site admitted)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {r : Realm} {w u t z m : World S} {e : Env}
  {f : Family} {i j k h fn : ObjectId} {strict sub : Bool}
  {x y : Input} {v : Payload} {d : Duration}
variable {p : Program} {n : String}

def Continue (strict : Bool) (e : Env) (fn : ObjectId) (sub : Bool) (d : Duration)
    (j : ObjectId) (w z : World S) : Option (String × Input) → Prop
  | none => z = w
  | some (name,y) => ∃ i u k t,
      Defined strict e name y w i u ∧ Lookup e y sub u i ∧
      Negated strict e fn d u j k t ∧ Invocation strict e y sub (negateDuration d) i k t z

def Next (p : Program) (d : Duration) :=
  ∀ n y, p.second = some (n,y) → p.first.family = y.family ∧
    (negateDuration d).valid = true ∧ Trial p.subtract y (negateDuration d)

theorem follow (strict : Bool) (live : Live e fn p.first.family w)
    (old : Stored e.base w j d) (ok : Next p d) :
    ∃ z, Continue strict e fn p.subtract d j w z p.second ∧ w.extendsHeap z := by
  cases more : p.second with
  | none => exact ⟨_,rfl,World.unchanged _⟩
  | some pair =>
    obtain ⟨n,y⟩ := pair
    obtain ⟨fam,neg,trial⟩ := ok _ _ more
    rw [fam] at live
    obtain ⟨i,u,made⟩ := define strict n live.dates trial
    have here := live.keep made.ext
    obtain ⟨k,t,reversed⟩ := negate strict here (old.keep made.ext) neg
    obtain ⟨z,call⟩ := invoke strict (here.dates.keep reversed.ext)
      (made.retained.keep reversed.ext) reversed.result trial
    exact ⟨_,⟨i,u,k,t,made,lookup here.dates made.retained _,reversed,call⟩,
      World.append made.ext (World.append reversed.ext call.ext)⟩

def Executed (strict : Bool) (p : Program) (e : Env) (fn : ObjectId) (w z : World S) :=
  ∃ i t d j u m,
    Defined strict e p.name p.first w i t ∧ Initialized strict e p d t j u ∧
    Lookup e p.first p.subtract u i ∧ Invocation strict e p.first p.subtract d i j u m ∧
    Continue strict e fn p.subtract d j m z p.second ∧
    Stored e.base z j d ∧ Held e p.first z i ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  admitted p.first.family = true ∧ (site p.first.family p.subtract).target.Listed ∧
  (TemporalBuiltin.Target.method "Duration" true "negated").Listed ∧
  ∀ {S : Type} {e fn} {w : World S},
    Live e fn p.first.family w → ∃ z, Executed strict p e fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨available,listed⟩,checks⟩ := ok
  cases hit : p.input.evaluate with
  | none =>
    rw [hit] at checks
    cases checks
  | some v =>
    rw [hit] at checks
    cases v <;> try solve | cases checks
    rename_i d
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp checks
    have start := tested first
    have next : Next p d := by
      intro n y found
      rw [found] at more
      obtain ⟨both,trial⟩ := Bool.and_eq_true_iff.mp more
      obtain ⟨same,neg⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨of_decide_eq_true same,neg,tested trial⟩
    refine ⟨available,TemporalBuiltin.listed listed,TemporalBuiltin.listed (by decide),?_⟩
    intro S e fn w env
    obtain ⟨i,t,date⟩ := define strict p.name env.dates start
    obtain ⟨j,u,duration⟩ := init (env.dates.keep date.ext) strict hit
    have wu := World.append date.ext duration.ext
    have here := (env.keep wu).dates
    have held := date.retained.keep duration.ext
    obtain ⟨m,call⟩ := invoke strict here held duration.result start
    have wm := World.append wu call.ext
    obtain ⟨z,last,mz⟩ := follow strict (env.keep wm) call.operand next
    exact ⟨_,i,t,d,j,u,m,date,duration,lookup here held _,call,last,call.operand.keep mz,
      call.kept.keep mz,World.append wm mz⟩

theorem realized (ok : Verified strict p) :
    ∃ z, Executed strict p TemporalShiftError.exampleEnv 12
      (TemporalShiftError.world p.first.family) z :=
  ok.2.2.2 (witness ok.1)

end JsProof.Test262.TemporalMonthOverflow
