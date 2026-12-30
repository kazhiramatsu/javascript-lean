import Test262TemporalMonthReferenceRead

/-!
Resolve the supplied year and ordinal before dropping the year.
A matching code alone is insufficient if the supplied day does not
exist. The two numerical overflow arguments remain independent.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

variable {l : Layout} {xs : List Period} {x : Row} {a b : Date} {z : Year}

def agrees (z : Year) (x : Row) :=
  decide (z.ordinal x.code = some x.month) && (Place.mk x.year x.month x.day).fits z

def excess (l : Layout) (z : Year) (x : Row) :=
  let n := min l.excess.constrain z.widths.length
  decide (z.widths.length < l.excess.reject ∧ 0 < l.excess.constrain) &&
    (Place.mk x.year n 1).fits z && decide (z.code n = l.excess.expected)

def values (xs : List Period) (l : Layout) (x : Row) : Bool :=
  match MonthReference.date xs x.code x.day, MonthReference.date xs l.excess.expected 1 with
  | some a,some _ => decide (a.year = x.referenceYear)
  | _,_ => false

def room (l : Layout) (x : Row) :=
  TagOrder.ordinary x.fields && TagOrder.ordinary (pairArgs l.system x false) &&
    TagOrder.ordinary (pairArgs l.system x true) &&
    TagOrder.ordinary (outside l.system x l.excess.reject) &&
    TagOrder.ordinary (outside l.system x l.excess.constrain)

def checkRow (xs : List Period) (l : Layout) (x : Row) : Bool :=
  match l.system.plan x.year with
  | none => false
  | some z => agrees z x && excess l z x && values xs l x && room l x

def checkWith (xs : List Period) (q : Program) :=
  allowed q.layout && !q.rows.isEmpty && decide (q.rows.length ≤ Arrays.maxLength) &&
    q.rows.all (checkRow xs q.layout)

def check (q : Program) :=
  (periods q.layout.system).any fun xs => checkWith xs q

structure Actual (z : Year) (x : Row) : Prop where
  existsMonth : 0 < x.month ∧ x.month ≤ z.widths.length
  number : z.code x.month = x.code
  valid : (Place.mk x.year x.month x.day).fits z
  retrieves : z.atDay (z.local x.month x.day) = some (x.month,x.day)

theorem actual (ok : agrees z x) : Actual z x := by
  rw [agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lo,hi,c⟩ := code_of_ordinal ok.1
  exact ⟨⟨lo,hi⟩,c,ok.2,fits_back ok.2⟩

structure Extra (l : Layout) (z : Year) (x : Row) : Prop where
  reject : z.widths.length < l.excess.reject
  positive : 0 < l.excess.constrain
  kept : (Place.mk x.year (min l.excess.constrain z.widths.length) 1).fits z
  observed : z.code (min l.excess.constrain z.widths.length) = l.excess.expected

theorem extra (ok : excess l z x) : Extra l z x := by
  unfold excess at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

end JsProof.Test262.TemporalMonthReference
