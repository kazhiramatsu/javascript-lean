import Test262TemporalDurationExactSumFields

/-!
Build the expected nanosecond value in BigInt arithmetic, then evaluate each explicit division and remainder. Multiplication and the order of factors come from the expression grammar.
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

inductive Source where
  | increment (more : Nat)
  | multiply (left right : Nat)
  deriving Lean.ToExpr

def nanos : Source → Int
  | .increment n => maximum + n
  | .multiply x y => (x : Int) * y

inductive TimeComputed (e : Env) (w : World S) : Source → Int → Prop where
  | more (x : Nat) : NumberRead e w → (Literal.integer maximum).Exact →
      run .add maximum x = some (.ok (maximum + x)) →
      TimeComputed e w (.increment x) (maximum + x)
  | times (x y : Nat) : run .mul x y = some (.ok ((x : Int)*y)) →
      TimeComputed e w (.multiply x y) ((x : Int)*y)

theorem computes (h : Context e sub w) (src : Source) : TimeComputed e w src (nanos src) := by
  cases src with
  | increment n => exact .more n h.max.read (exactInt (by decide +kernel)) rfl
  | multiply x y => exact .times _ _ rfl

def factors : List ((Int × Int) × Int) := [
  ((24,60),24*60),((24*60,60),24*60*60),((24*60*60,1000000000),86400000000000),
  ((60,60),60*60),((60*60,1000000000),3600000000000),((60,1000000000),60000000000)]

theorem products : ∀ item, item ∈ factors →
    run .mul item.1.1 item.1.2 = some (.ok item.2) := by
  intro item mem
  simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def pieces (n : Int) : List Int :=
  [n.tdiv 86400000000000,(n.tdiv 3600000000000).tmod 24,(n.tdiv 60000000000).tmod 60,
   (n.tdiv 1000000000).tmod 60,(n.tdiv 1000000).tmod 1000,(n.tdiv 1000).tmod 1000,n.tmod 1000]

inductive PartEval (n : Int) : Int → Int → Int → Prop where
  | day (q : Int) : run .div n 86400000000000 = some (.ok q) → PartEval n 86400000000000 0 q
  | middle (scale base q z : Int) : run .div n scale = some (.ok q) →
      run .mod q base = some (.ok z) → PartEval n scale base z
  | last (z : Int) : run .mod n 1000 = some (.ok z) → PartEval n 1 1000 z

def widths : List (Int × Int) :=
  [(86400000000000,0),(3600000000000,24),(60000000000,60),(1000000000,60),
    (1000000,1000),(1000,1000),(1,1000)]

inductive Calculated (n : Int) : List (Int × Int) → List Int → Prop where
  | nil : Calculated n [] []
  | cons {scale base value more rest} : PartEval n scale base value → Calculated n more rest →
      Calculated n ((scale,base)::more) (value::rest)

theorem divisions (n : Int) : Calculated n widths (pieces n) :=
  .cons (.day _ rfl) (.cons (.middle _ _ _ _ rfl rfl)
   (.cons (.middle _ _ _ _ rfl rfl) (.cons (.middle _ _ _ _ rfl rfl)
   (.cons (.middle _ _ _ _ rfl rfl) (.cons (.middle _ _ _ _ rfl rfl)
   (.cons (.last _ rfl) .nil))))))

end JsProof.Test262.TemporalDurationExactSum
