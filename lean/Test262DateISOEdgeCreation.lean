import Test262DateISOEdgeRealm

/-! The helper writes year, month, day and then the four time fields.
The month decrement and each subsequent millisecond shift are exact
as binary64 integer operations. Year 0 is used directly by the setter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateISOEdge
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open IntrinsicOwn (HasSlot)
set_option exponentiation.threshold 4096

structure Stamp where
  year : Int
  month : Int
  day : Int
  hour : Int
  minute : Int
  second : Int
  milli : Int
  deriving Lean.ToExpr

def Stamp.calendar (s : Stamp) : List Epoch :=
  [.finite s.year,.finite (s.month - 1),.finite s.day]
def Stamp.clock (s : Stamp) : List Epoch :=
  [.finite s.hour,.finite s.minute,.finite s.second,.finite s.milli]

def ExactNumber (n : Int) :=
  (Number.ofInt n).finiteUnits = some (decide (n < 0),n.natAbs*2^1074)

theorem exact_number {n : Int} (h : Dates.exact n = true) : ExactNumber n := by
  apply Number.int_exact
  have limit : -9007199254740991 ≤ n ∧ n ≤ 9007199254740991 := of_decide_eq_true h
  apply Nat.le_trans _ (show 9007199254740991 ≤ 2^53 by decide)
  cases n with
  | ofNat _ => exact Int.ofNat_le.mp limit.2
  | negSucc _ => exact Int.ofNat_le.mp (Int.le_of_neg_le_neg limit.1)

def exactSum (n d : Int) := Dates.exact n && Dates.exact d && Dates.exact (n+d)
def ExactSum (n d : Int) := ExactNumber n ∧ ExactNumber d ∧ ExactNumber (n+d)

theorem exact_sum {n d} (ok : exactSum n d = true) : ExactSum n d := by
  rw [exactSum,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨exact_number ok.1.1,exact_number ok.1.2,exact_number ok.2⟩

def yearSetter := Method.set true .fullYear
def timeSetter := Method.set true .hours

def compute (s : Stamp) : Option Int := do
  guard (exactSum s.month (-1))
  let .store first ← numericEdit yearSetter (.finite 0) s.calendar | none
  let .store (.finite n) ← numericEdit timeSetter first s.clock | none
  return n

structure Written (s : Stamp) (n : Int) (w : World Unit) (i : ObjectId) (t : World Unit) : Prop where
  month : ExactSum s.month (-1)
  zero : Construct (.millis 0) (.finite 0)
  history : ∃ a b e, DateRealm.Created table.realm w (.finite 0) i a ∧
    DateTable.Wrote table yearSetter a i s.calendar e b ∧
    DateRealm.Holds table.realm b i e ∧
    DateTable.Wrote table timeSetter b i s.clock (.finite n) t
  slot : DateRealm.Holds table.realm t i (.finite n)
  read : DateTable.Read table t i .getTime (.finite n) (.finite n)
  preserved : w.extendsHeap t

theorem build {s n w} (h : Ready w) (ok : compute s = some n) :
    ∃ i t, Written s n w i t ∧ Ready t := by
  unfold compute at ok
  cases check : exactSum s.month (-1) with
  | false => rw [check] at ok; cases ok
  | true =>
    rw [check] at ok
    cases first : numericEdit yearSetter (.finite 0) s.calendar with
    | none => rw [first] at ok; cases ok
    | some a =>
      rw [first] at ok
      cases a with
      | leave => cases ok
      | store e =>
        change (do
          let .store (.finite t) ← numericEdit timeSetter e s.clock | none
          pure t) = some n at ok
        cases second : numericEdit timeSetter e s.clock with
        | none => rw [second] at ok; cases ok
        | some b =>
          rw [second] at ok
          cases b with
          | leave => cases ok
          | store last =>
            cases last with
            | invalid => cases ok
            | finite v =>
              cases ok
              obtain ⟨i,w₀,zero,created,live⟩ := DateTable.start h.date
                (show (Dates.Input.millis 0).eval = some (.finite 0) from rfl)
              obtain ⟨calendar,one,mid⟩ := DateTable.wrote live created.holds first
              obtain ⟨clock,two,done⟩ := DateTable.wrote one mid second
              have kept := h.keep created.extendsOld
              refine ⟨i,_,⟨exact_sum check,zero,⟨_,_,e,created,calendar,mid,clock⟩,
                done,DateTable.time two done,created.extendsOld.1,fun j o old => ?_⟩,
                (kept.set calendar.frame one).set clock.frame two⟩
              have ne : j ≠ i := by
                intro eq
                rw [eq,created.fresh] at old
                cases old
              obtain ⟨same,prior⟩ := created.extendsOld.2 j o old
              exact ⟨same,((w₀.put i e).put_other ne (.finite n)).trans
                ((w₀.put_other ne e).trans prior)⟩

end JsProof.Test262.DateISOEdge
