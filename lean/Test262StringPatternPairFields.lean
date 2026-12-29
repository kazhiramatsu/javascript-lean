import Test262StringPatternPairExec

/-! The two arrays are retained. Check strict equality on each
projection and iterate to the second array's own length. Both the
true and the final false branch use a fresh ordinary Get. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternPair
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringPatternValues (read Read read_ok)
open RegExpArray (Pair guardAt)

def compare (h : World) (p : Pair) (key : Key) : Bool :=
  match read h p.actual key,read h p.expected key with
  | some x,some y => ArraySearch.equal .indexOf x y
  | _,_ => false

def Compared (h : World) (p : Pair) (key : Key) :=
  ∃ x y, Read h p.actual key x ∧ Read h p.expected key y ∧
    ArraySearch.equal .indexOf x y = true

theorem compared (ok : compare h p key = true) : Compared h p key := by
  unfold compare at ok
  split at ok
  next x y a b => exact ⟨x,y,read_ok a,read_ok b,ok⟩
  next => cases ok

abbrev lengthRead (h : World) (p : Pair) (size : Nat) :=
  read h p.expected Assign.lengthKey = some (.primitive (.number (.ofNat size)))

def Limit (h : World) (p : Pair) (size : Nat) :=
  Read h p.expected Assign.lengthKey (.primitive (.number (.ofNat size)))

def loop (h : World) (p : Pair) (size i : Nat) : Nat → Bool
  | 0 => decide (lengthRead h p size) && !guardAt i size
  | n+1 => decide (lengthRead h p size) && guardAt i size &&
      compare h p (Assign.indexKey i) && loop h p size (i+1) n

inductive Iterated (h : World) (p : Pair) (size : Nat) : Nat → Prop where
  | done : Limit h p size → guardAt size size = false → Iterated h p size size
  | step : i < size → Limit h p size → guardAt i size = true →
      Compared h p (Assign.indexKey i) → Iterated h p size (i+1) → Iterated h p size i

theorem iterated (bound : i+n = size) (ok : loop h p size i n = true) :
    Iterated h p size i := by
  induction n generalizing i with
  | zero =>
    have eq : i = size := bound
    subst i
    rw [loop,Bool.and_eq_true] at ok
    refine .done (read_ok (of_decide_eq_true ok.1)) ?_
    cases g : guardAt size size with
    | false => rfl
    | true => rw [g] at ok;cases ok.2
  | succ n ih =>
    rw [loop,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨len,test⟩,item⟩,more⟩ := ok
    have less : i < size := by
      rw [← bound,Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    refine .step less (read_ok (of_decide_eq_true len)) test (compared item) (ih ?_ more)
    rw [Nat.succ_add,← Nat.add_succ];exact bound

def fields (h : World) (p : Pair) : Bool :=
  compare h p Assign.lengthKey && compare h p RegExpUnit.indexKey &&
  compare h p RegExpUnit.inputKey &&
    match (h.node p.expected).bind Arrays.lengthOf with
    | some (n,_) => decide (n ≤ 64) && loop h p n 0 n
    | none => false

def Observed (h : World) (p : Pair) :=
  Compared h p Assign.lengthKey ∧ Compared h p RegExpUnit.indexKey ∧
  Compared h p RegExpUnit.inputKey ∧
    ∃ n, n ≤ 64 ∧ Iterated h p n 0

theorem observed (ok : fields h p = true) : Observed h p := by
  rw [fields,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨len,index⟩,input⟩,rest⟩ := ok
  refine ⟨compared len,compared index,compared input,?_⟩
  split at rest
  next n _ _ =>
    rw [Bool.and_eq_true] at rest
    exact ⟨n,of_decide_eq_true rest.1,iterated (Nat.zero_add n) rest.2⟩
  next => cases rest

end JsProof.Test262.StringPatternPair
