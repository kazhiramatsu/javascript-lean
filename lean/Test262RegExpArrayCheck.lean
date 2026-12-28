import Test262RegExpOperand
import NumberOrder

/-! SameValue assertions compare the actual primitive results of the
left and right gets. The bounded loop uses the array length read from
the right side. Its Number guard agrees with the iteration bound
throughout the ordinary integer index domain. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArray
open Objects
open Values (Number Datum Text)
open StringScripts (World getter)
open RegExpExecArguments (read Saw saw)
open RegExpUnit (indexKey inputKey)

structure Pair where
  actual : ObjectId
  expected : ObjectId

def compare (h : World) (p : Pair) (k : Key) :=
  match StringMutation.read h p.actual k with
  | some (.primitive d,t) =>
    match StringMutation.read t p.expected k with
    | some (.primitive v,_) => Harness.same d v
    | _ => false
  | _ => false

def Compared (h : World) (p : Pair) (k : Key) :=
  ∃ d v, Get getter h p.actual k (.object p.actual) 3 (.normal (.primitive d),h) ∧
    Get getter h p.expected k (.object p.expected) 3 (.normal (.primitive v),h) ∧
    Harness.same d v = true

theorem compared (ok : compare h p k = true) : Compared h p k := by
  unfold compare at ok
  split at ok
  next d t first =>
    have same := RegExpExecReuse.preserved first
    subst t
    split at ok
    next v u second =>
      have same := RegExpExecReuse.preserved second
      subst u
      exact ⟨d,v,StringMutation.read_iff.mp first,StringMutation.read_iff.mp second,ok⟩
    next => cases ok
  next => cases ok

def loop (h : World) (p : Pair) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => compare h p (Assign.indexKey i) && loop h p (i+1) n

def guardAt (i size : Nat) := (Number.ofNat i).lt (.ofNat size)

inductive Iterated (h : World) (p : Pair) (size : Nat) : Nat → Prop where
  | done : Saw h p.expected Assign.lengthKey (.number (.ofNat size)) →
      guardAt size size = false → Iterated h p size size
  | step : Saw h p.expected Assign.lengthKey (.number (.ofNat size)) →
      guardAt i size = true → Compared h p (Assign.indexKey i) →
      Iterated h p size (i+1) → Iterated h p size i

theorem iterated (small : size ≤ Arrays.maxLength)
    (length : Saw h p.expected Assign.lengthKey (.number (.ofNat size)))
    (bound : i+n = size) (ok : loop h p i n = true) : Iterated h p size i := by
  have safe : size ≤ 2^53 := Nat.le_trans small (by decide)
  induction n generalizing i with
  | zero =>
    have same : i = size := bound
    subst i
    exact .done length (by rw [guardAt,Number.natural_lt safe safe,decide_eq_false (Nat.lt_irrefl _)])
  | succ n ih =>
    have less : i < size := by rw [← bound,Nat.add_succ];exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have within := Nat.le_trans (Nat.le_of_lt less) safe
    obtain ⟨item,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .step length ?_ (compared item) (ih ?_ rest)
    · rw [guardAt,Number.natural_lt within safe,decide_eq_true less]
    · rw [Nat.succ_add,← Nat.add_succ];exact bound

def instanceCheck (h : World) (p : Pair) : Option Bool → Bool
  | none => true
  | some b => RegExpOperand.member h p.actual b

def instanceSeen (h : World) (p : Pair) : Option Bool → Prop
  | none => True
  | some b => RegExpMatch.Resolved h RegExpOperand.arrayChain ∧ (b = true ↔ Reach h p.actual 1)

def inspect (h : World) (p : Pair) (n : Nat) (brand : Option Bool) :=
  (((instanceCheck h p brand && decide (n ≤ Arrays.maxLength)) &&
     (compare h p Assign.lengthKey && read h p.expected Assign.lengthKey (.number (.ofNat n)))) &&
    (compare h p indexKey && compare h p inputKey)) && loop h p 0 n

structure Observed (h : World) (p : Pair) (n : Nat) (brand : Option Bool) : Prop where
  array : instanceSeen h p brand
  length : Compared h p Assign.lengthKey
  index : Compared h p indexKey
  input : Compared h p inputKey
  elements : Iterated h p n 0

theorem observed (ok : inspect h p n brand = true) : Observed h p n brand := by
  obtain ⟨a,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,attrs⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨pre,counts⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨hit,small⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨count,length⟩ := Bool.and_eq_true_iff.mp counts
  obtain ⟨index,input⟩ := Bool.and_eq_true_iff.mp attrs
  refine ⟨?_,compared count,compared index,compared input,
    iterated (of_decide_eq_true small) (saw length) (Nat.zero_add n) rows⟩
  cases brand with
  | none => exact True.intro
  | some => exact RegExpOperand.instance_checked hit

end JsProof.Test262.RegExpArray
