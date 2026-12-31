import Test262TemporalDurationExactSumBig

/-!
Use the expected BigInt calculation independently of the duration operation. Prove every Number cast, the optional extra day and the exact ten helper fields. Large directly written integers must have an exact binary64 representation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExactSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Literal)
open TemporalDurationExcess (Env Context action signs)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (Resolved resolved)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Resolution (Captured Saved field save)
open Objects.Temporal.SubsecondShift (maximum)
open BinaryScript.Big (run)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}

inductive Goal where
  | direct (us ns : Nat)
  | fromTime (src : Source) (plusDay : Bool)
  deriving Lean.ToExpr

def headDays (flag : Bool) (n : Int) : Int :=
  if flag then 1 + n.tdiv 86400000000000 else n.tdiv 86400000000000

def expectation : Goal → List Int
  | .direct us ns => [0,0,0,0,0,0,0,0,us,ns]
  | .fromTime src flag =>
    let n := nanos src
    [0,0,0,headDays flag n] ++ (pieces n).drop 1

def goodTime : Goal → Bool
  | .direct _ _ => true
  | .fromTime src flag =>
    let n := nanos src
    (pieces n).all precise && (!flag ||
      decide (JSONDecimal.add (.ofInt 1) (.ofInt (n.tdiv 86400000000000)) =
        some (.ofInt (headDays flag n))))

def agrees (d : Duration) (goal : Goal) :=
  goodTime goal && (expectation goal).all precise &&
    decide (d.fields = expectation goal)

structure Reference (e : Env) (w : World S) (src : Source) (flag : Bool) : Prop where
  computed : TimeComputed e w src (nanos src)
  constants : ∀ item, item ∈ factors → run .mul item.1.1 item.1.2 = some (.ok item.2)
  split : Calculated (nanos src) widths (pieces (nanos src))
  cast : ∀ x, x ∈ pieces (nanos src) → (Literal.integer x).Exact
  extra : flag = true → JSONDecimal.Adds (.ofInt 1) (.ofInt ((nanos src).tdiv 86400000000000))
    (.ofInt (headDays flag (nanos src)))

theorem reference {src flag} (h : Context e sub w) (ok : goodTime (.fromTime src flag) = true) :
    Reference e w src flag := by
  unfold goodTime at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  refine ⟨computes h src,products,divisions _,fun x mem => exactInt (checkedEntry ok.1 mem),?_⟩
  intro eq
  subst flag
  exact JSONDecimal.add_iff.mp (of_decide_eq_true ok.2)

structure Compared (e : Env) (w : World S) (d : Duration) (goal : Goal) : Prop where
  formula : ∀ src flag, goal = .fromTime src flag → Reference e w src flag
  helper : TemporalHelpers.Matches (.duration d) .duration ((expectation goal).map Literal.integer)

theorem literalExact {xs : List Int} (ok : xs.all precise = true)
    {x : Literal} (mem : x ∈ xs.map Literal.integer) : x.Exact := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases mem with
    | head => exact exactInt ok.1
    | tail _ rest => exact ih ok.2 rest

theorem compared {goal} (h : Context e sub w) (ok : agrees d goal = true) :
    Compared e w d goal := by
  rw [agrees,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have fields : TemporalHelpers.observe (.duration d) =
      some (.duration,(expectation goal).map Literal.integer) := by
    rw [← ok.2]
    rfl
  refine ⟨?_,⟨rfl,(TemporalHelpers.observed fields).2,?_,fields⟩⟩
  · rintro src flag rfl
    exact reference h ok.1.1
  · intro x mem
    exact literalExact ok.1.2 mem

end JsProof.Test262.TemporalDurationExactSum
