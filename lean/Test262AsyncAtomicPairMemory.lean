import Test262AsyncAtomicPairOrder
import Test262BigIntConversionCast
import Test262AtomicNumber
import Test262AtomicViewsLayout

/-!
Two increments and separate wait reads share an isolated block. The data slot remains zero for every merge preserving the two per-cell histories. The helper can observe any number of zero and one values before both successful reads of two.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

open AtomicAgent (Merge Ordered Together)

def expected (v : View) : Datum := if v.layout.big then .big 2 else .number (.ofNat 2)

theorem exact_count :
    BigIntConversion.Called (.primitive (.number (.ofNat 2))) (.value 2) ∧
      AtomicNotify.normalize (.ofNat 2) = .finite 2 :=
  ⟨BigIntConversion.called_iff.mp (by kernel_rfl),AtomicNotify.positive (by decide)⟩

inductive Form where
  | timeout | index
  deriving Lean.ToExpr, Repr, DecidableEq

def indexArg : Form → Datum
  | .timeout => .number .posZero
  | .index => .undef

def timeoutArg : Form → Agent → Option Datum
  | .timeout,.a => some .undef
  | _,_ => none

theorem no_deadline (f : Form) (x : Agent) :
    AtomicStoreViews.toNumber ((timeoutArg f x).getD .undef) = some .nan ∧
    AtomicImmediate.clamp .nan = .infinity := by
  cases f <;> cases x <;> exact ⟨rfl,rfl⟩

theorem indexed (f : Form) :
    ∃ n, AtomicStoreViews.toNumber (indexArg f) = some n ∧
      AtomicAccess.numberIndex n = .ok 0 ∧
      ∀ v : View, AtomicAccess.access .waitAsync v.layout.target (AtomicViews.indexOf n) () =
        (.ok ⟨v.layout.fixed.record,0,0⟩,()) := by
  cases f
  · exact ⟨.posZero,rfl,rfl,by intro v; cases v <;> rfl⟩
  · exact ⟨.nan,rfl,rfl,by intro v; cases v <;> rfl⟩

def second (v : View) : Record :=
  ⟨⟨.arithmetic false (v.word 1),.discard⟩,1,⟨.modify,1,2⟩⟩

theorem increment (v : View) :
    (second v).Checked v.format ∧
    v.format.box (inspected v.layout 2).reply.result = .primitive (expected v) := by
  cases v <;> exact ⟨⟨AtomicCell.transfer_iff.mp rfl,rfl⟩,rfl⟩

def afterOne (v : View) : Nat → List Record
  | 0 => [second v,inspected v.layout 2,inspected v.layout 2]
  | n+1 => inspected v.layout 1 :: afterOne v n

def counters (v : View) (ones : Nat) : Nat → List Record
  | 0 => AtomicAgent.mark v :: afterOne v ones
  | n+1 => inspected v.layout 0 :: counters v ones n

def loads (v : View) := [inspected v.layout 0,inspected v.layout 0]

theorem atomic (v : View) (ones zeros : Nat) :
    Ordered (counters v ones zeros) ∧ Ordered (loads v) := by
  have tail : Ordered (afterOne v ones) := by
    induction ones with
    | zero =>
      intro r mem
      cases mem with
      | head => rfl
      | tail _ mem =>
        cases mem with
        | head => rfl
        | tail _ mem =>
          cases mem with
          | head => rfl
          | tail _ bad => cases bad
    | succ _ ih =>
      intro r mem
      cases mem with
      | head => rfl
      | tail _ more => exact ih r more
  constructor
  · induction zeros with
    | zero =>
      intro r mem
      cases mem with
      | head => rfl
      | tail _ more => exact tail r more
    | succ _ ih =>
      intro r mem
      cases mem with
      | head => rfl
      | tail _ more => exact ih r more
  · intro r mem
    cases mem with
    | head => rfl
    | tail _ mem =>
      cases mem with
      | head => rfl
      | tail _ bad => cases bad

theorem counter (v : View) (little : Bool) (i j : Nat) :
    ∃ h, Serial v.format (v.counter little) (counters v j i) zeros h ∧
      (v.counter little).read h = 2 := by
  have initial : (v.counter little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  have width : (v.counter little).width = v.format.width := by cases v <;> rfl
  let k := (AtomicAgent.mark v).commit (v.counter little) zeros
  let h := (second v).commit (v.counter little) k
  have seen : (v.counter little).read k = 1 :=
    Record.observes (AtomicAgent.marked v) width initial
  have ready : (v.counter little).read h = 2 :=
    Record.observes (increment v).1 width seen
  have tail : Serial v.format (v.counter little) (afterOne v j) k h := by
    induction j with
    | zero =>
      exact .cons seen (increment v).1
        (.cons ready ⟨.read,rfl⟩ (.cons ready ⟨.read,rfl⟩ .nil))
    | succ _ ih => exact .cons seen ⟨.read,rfl⟩ ih
  refine ⟨h,?_,ready⟩
  induction i with
  | zero => exact .cons initial (AtomicAgent.marked v) tail
  | succ _ ih => exact .cons initial ⟨.read,rfl⟩ ih

theorem physical (v : View) (little : Bool)
    (weave : Merge (loads v) (counters v j i) order) :
    ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
      (v.data little).read t = 0 ∧ (v.counter little).read t = 2 := by
  have zero : (v.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  have data : Serial v.format (v.data little) (loads v) zeros zeros :=
    .cons zero ⟨.read,rfl⟩ (.cons zero ⟨.read,rfl⟩ .nil)
  obtain ⟨k,count,two⟩ := counter v little i j
  obtain ⟨sc,reads⟩ := atomic v j i
  obtain ⟨t,log,a,b⟩ := weave.interleave
    (AtomicAgent.separate v little).1 (AtomicAgent.separate v little).2 data count reads sc
    rfl rfl (by cases v <;> rfl) (by cases v <;> rfl)
  exact ⟨t,log,a.trans zero,b.trans two⟩

end JsProof.Test262.AsyncAtomicPair
