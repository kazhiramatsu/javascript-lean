import Test262MathGatherPrefix
import Test262MathExactCompute

/-!
Both extrema and hypot gather the complete list before the arithmetic step. A NaN absorbs any extreme only after all arguments have converted normally. Throwing during conversion bypasses every arithmetic branch, including hypot with an infinite prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathGather
open JsProof.Values JsProof.Objects

inductive Family where
  | extreme (greatest : Bool)
  | hypot
  deriving Repr, DecidableEq, Lean.ToExpr

def Family.method : Family → MathExact.Method
  | .extreme g => .extreme g
  | .hypot => .hypot

def Family.name : Family → String
  | .extreme true => "max"
  | .extreme false => "min"
  | .hypot => "hypot"

variable {S : Type}

def invoke (ops : Strings.Ops S) (f : Family) (h : Heap S) (xs : List Val) :=
  (collect ops h xs).bind fun result =>
    result.bind fun ns t => (MathExact.compute ns f.method).map (fun n => (.normal n,t))

inductive Called (ops : Strings.Ops S) (f : Family) (h : Heap S) (xs : List Val) :
    Outcome S Number → Prop
  | normal (converted : Prefix ops h xs ns t) (equal : MathExact.compute ns f.method = some n)
      (branch : MathExact.Computes ns f.method n) :
      Called ops f h xs (.normal n,t)
  | typeError (failed : Gathered ops h xs (.typeError,t)) : Called ops f h xs (.typeError,t)
  | thrown (failed : Gathered ops h xs (.throwValue e,t)) : Called ops f h xs (.throwValue e,t)

variable {ops : Strings.Ops S} {f : Family} {h u : Heap S} {xs : List Val}

theorem invoke_iff : invoke ops f h xs = some out ↔ Called ops f h xs out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,entered,rest⟩ := Assign.bind_some_iff.mp ok
    have gathered := collect_iff.mp entered
    cases c with
    | typeError => cases rest; exact .typeError gathered
    | throwValue => cases rest; exact .thrown gathered
    | normal ns =>
      obtain ⟨n,hit,rfl⟩ := Assign.map_some rest
      cases gathered with
      | done complete => exact .normal complete hit (MathExact.computed hit)
  · intro ok
    cases ok with
    | typeError failed | thrown failed => rw [invoke,failed.run]; rfl
    | normal converted equal _ =>
      rw [invoke,converted.complete]
      dsimp only [Option.bind,Outcome.bind]
      rw [equal]
      rfl

theorem Called.unique (p : Called ops f h xs out) (q : Called ops f h xs other) :
    out = other := Option.some.inj ((invoke_iff.mpr p).symm.trans (invoke_iff.mpr q))

theorem Called.complete (p : Called ops f h xs (.normal n,u)) :
    ∃ ns, ns.length = xs.length ∧ Prefix ops h xs ns u ∧ MathExact.Computes ns f.method n := by
  cases p with
  | normal a _ b => exact ⟨_,a.length,a,b⟩

theorem Called.cut (p : Called ops f h xs (.throwValue e,u)) :
    ∃ pre v suffix ns t, xs = pre ++ v::suffix ∧ Prefix ops h pre ns t ∧
      One ops t v (.throwValue e,u) ∧ ∀ (other : Family) (ys : List Val),
        Called ops other h (pre ++ v::ys) (.throwValue e,u) := by
  cases p with
  | thrown fail =>
    cases fail with
    | thrown a b => exact ⟨_,_,_,_,_,rfl,a,b,fun _ _ => .thrown (.thrown a b)⟩

theorem nan_absorbs (g : Bool) (ns : List Number) (member : Number.nan ∈ ns) (best : Number) :
    MathExact.extreme g best ns = Number.nan := by
  induction ns generalizing best with
  | nil => cases member
  | cons n rest ih =>
    rw [MathExact.extreme]
    cases member with
    | head => rfl
    | tail _ mem =>
      split
      · rfl
      · exact ih mem _

theorem extreme_nan (p : Prefix ops h xs ns u) (member : Number.nan ∈ ns) (g : Bool) :
    Called ops (.extreme g) h xs (.normal .nan,u) := by
  have result : MathExact.compute ns (Family.extreme g).method = some Number.nan :=
    congrArg some (nan_absorbs g ns member _)
  exact .normal p result (MathExact.computed result)

theorem numeric_nan (ops : Strings.Ops S) (h : Heap S) (ns : List Number)
    (member : Number.nan ∈ ns) (g : Bool) :
    Called ops (.extreme g) h (values ns) (.normal .nan,h) :=
  extreme_nan (numbers ops h ns) member g

end JsProof.Test262.MathGather
