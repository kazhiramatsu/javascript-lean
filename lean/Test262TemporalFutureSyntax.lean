import Test262TemporalFutureCalendars

/-!
Keep the order of the callback arguments. A constructor's calendar position
varies by family. The arguments on either side are already evaluated
primitive literals, including the reference year or day when present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

inductive Op where
  | construct | fromString | compare | equals | withCalendar
  deriving DecidableEq, Lean.ToExpr

def Op.member : Op → Bool
  | .equals | .withCalendar => true
  | _ => false

def Op.name : Op → String
  | .construct => "constructor"
  | .fromString => "from"
  | .compare => "compare"
  | .equals => "equals"
  | .withCalendar => "withCalendar"

def target (f : Family) (op : Op) : TemporalBuiltin.Target :=
  if op = .construct then .ctor f.name else .method f.name op.member op.name

inductive Argument where
  | annotation (zoned : Bool)
  | fields (data : TemporalTypes.Bag)
  | name
  | position (left right : List TemporalConstruct.Literal)
  deriving Lean.ToExpr

structure Trial where
  input : Argument
  first : Bool
  deriving Lean.ToExpr

structure Program where
  family : Family
  op : Op
  binding : Option TemporalConstruct.Input
  trials : List Trial
  deriving Lean.ToExpr

def calendarIndex : Family → Option Nat
  | .date => some 3
  | .dateTime => some 9
  | .yearMonth | .monthDay | .zonedDateTime => some 2
  | _ => none

def Argument.check (f : Family) (op : Op) (a : Argument) : Bool :=
  match op,a with
  | .construct,.position left right =>
    decide (calendarIndex f = some left.length) &&
      (TemporalConstruct.Input.mk f (left ++ .missing::right)).evaluate.isSome
  | .withCalendar,.name => true
  | .construct,_ | .withCalendar,_ => false
  | _,.annotation zoned => decide (zoned = decide (f = .zonedDateTime))
  | _,.fields data =>
    TemporalTypes.admissible [.year,.month,.monthCode,.day,.timeZone] data
  | _,_ => false

def Trial.check (f : Family) (op : Op) (a : Trial) :=
  (a.first || decide (op = .compare)) && a.input.check f op

def initialized (p : Program) : Bool :=
  match p.binding with
  | none => decide (p.op = .construct ∨ p.op = .fromString)
  | some x => TemporalInvalid.appropriate p.family x

def check (p : Program) :=
  (target p.family p.op).admitted && (calendarIndex p.family).isSome &&
    initialized p && !p.trials.isEmpty && p.trials.all (Trial.check p.family p.op)

structure Checked (p : Program) : Prop where
  listed : (target p.family p.op).Listed
  dates : (calendarIndex p.family).isSome = true
  prepared : initialized p = true
  nonempty : p.trials.isEmpty = false
  trials : ∀ a, a ∈ p.trials → a.check p.family p.op = true

theorem checked {p : Program} (h : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨api,dates⟩,init⟩,calls⟩,rows⟩ := h
  exact ⟨TemporalBuiltin.listed api,dates,init,calls,(Values.checked_all _ _).mp rows⟩

end JsProof.Test262.TemporalFuture
