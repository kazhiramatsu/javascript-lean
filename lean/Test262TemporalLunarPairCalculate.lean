import Test262TemporalLunarPairRead

/-!
Compute the two factory calls from their separate inputs. Equality
requires a common ISO payload and calendar. For a year-month, check
the asserted reference day against the rendered ISO digits. Numeric
overflow uses a different input for each policy.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl

/-- With a positive month number and day 1, constrain only needs the
upper bound supplied by the requested year. -/
def limited (p : Params) (x : Row) (n : Nat) : Option DateValue :=
  if 0 < n then match p.system.plan x.year with
    | none => none
    | some z => createDate p.system p.kind (outside p.kind x (min n z.widths.length))
  else none

def rejected (p : Params) (x : Row) (n : Nat) :=
  Fault.diagnose p.system p.kind ((outside p.kind x n).prepare p.system.eras p.kind) true

def extraCheck (p : Params) (x : Row) (o : Overflow) :=
  decide (rejected p x o.reject = some .invalid) &&
  match limited p x o.constrain with
  | none => false
  | some v => (payload p.kind v).valid && decide ((v.read p.system p.kind).monthCode = o.expected.text)

def reference (k : CalendarYear.Kind) (v : DateValue) (x : Row) :=
  if k == .yearMonth then
    decide (x.referenceDay = some (TemporalMerge.readDigits (TemporalMerge.datePart v)))
  else true

def observations (p : Params) (x : Row) (v : DateValue) :=
  (payload p.kind v).valid && reference p.kind v x &&
    TemporalLunarUpdate.agrees p v (x.expected p.kind)

def construct (p : Params) (x : Row) (byCode : Bool) :=
  createDate p.system p.kind (x.input p.kind byCode)

def pair (p : Params) (x : Row) : Bool :=
  match construct p x false with
  | none => false
  | some v => decide (construct p x true = some v) && observations p x v

def room (p : Params) (x : Row) (o : Overflow) :=
  TagOrder.ordinary x.fields &&
    TagOrder.ordinary (arguments p (x.input p.kind false)) &&
    TagOrder.ordinary (arguments p (x.input p.kind true)) &&
    TagOrder.ordinary (arguments p (outside p.kind x o.reject)) &&
    TagOrder.ordinary (arguments p (outside p.kind x o.constrain))

def checkRow (l : Layout) (x : Row) :=
  room l.params x l.excess && pair l.params x && extraCheck l.params x l.excess

def check (q : Program) :=
  allowed q.layout.params.system && !q.rows.isEmpty &&
    decide (q.rows.length ≤ Arrays.maxLength) && q.rows.all (checkRow q.layout)

variable {p : Params} {o : Overflow} {x : Row} {v a b : DateValue}

structure Calculated (p : Params) (x : Row) (v : DateValue) : Prop where
  number : construct p x false = some v
  code : construct p x true = some v
  valid : (payload p.kind v).valid
  checked : TemporalLunarUpdate.Observed p v (x.expected p.kind)
  day : p.kind = .yearMonth → x.referenceDay = some (TemporalMerge.datePart v).day

theorem calculated (ok : pair p x) : ∃ v, Calculated p x v := by
  unfold pair at ok
  cases made : construct p x false with
  | none => rw [made] at ok; cases ok
  | some v =>
    rw [made] at ok
    dsimp only at ok
    rw [Bool.and_eq_true,decide_eq_true_eq,observations,Bool.and_eq_true,Bool.and_eq_true] at ok
    refine ⟨v,made,ok.1,ok.2.1.1,
      TemporalLunarUpdate.observed (created made).2 ok.2.2,?_⟩
    intro ym
    have h := ok.2.1.2
    rw [reference,ym,ite_eq_left (by rfl),TemporalMerge.day_digits,decide_eq_true_eq] at h
    exact h

end JsProof.Test262.TemporalLunarPair
