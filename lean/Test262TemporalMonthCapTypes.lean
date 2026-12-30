import Test262TemporalMonthCapStage

/-!
Use the same entry for destructuring, ordinary property reads,
calendar conversion and the default reference year. All early probes
require ISO year 1972. The last successful day may have a different year.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

def text (s : String) : Objects.Value := .primitive (.text (ascii s))
def codeValue (a : Entry) := text a.code.text

def rowFields (k : Kind) (a : Entry) : Enumerate.Fields :=
  let code := (ascii "monthCode",codeValue a)
  let year := numeric (firstYear a)
  match k with
  | .western _ => [(ascii "month",numeric a.code.number),code,
      (ascii "daysInMonth",numeric (westernDays a.code.number))]
  | .lunar => [code,(ascii "referenceYear30",year)]
  | .leap _ => [code,(ascii "referenceYear",year)]
  | _ => []

def tuple (a : Entry) :=
  codeValue a :: match a.reference with
    | some y => [numeric y]
    | none => []

structure Query where
  day : Nat
  year : Option Nat := none
  deriving DecidableEq, Repr

def Kind.before : Kind → List Query
  | .western y => [⟨1,none⟩,⟨1,some y⟩]
  | .extra | .leap _ => []
  | .lunar => [⟨1,none⟩,⟨29,none⟩]
  | _ => [⟨1,none⟩]

def args (s : Civil.System) (a : Entry) (q : Query) : Enumerate.Fields :=
  [(ascii "calendar",text s.name)] ++
  (match q.year with
    | none => [(ascii "monthCode",codeValue a)]
    | some n => [(ascii "year",numeric n),(ascii "month",numeric a.code.number)]) ++
  [(ascii "day",numeric q.day)]

def point (d : Nat) : Query := ⟨d,none⟩

def matching (s : Civil.System) (a : Entry) (q : Query) :=
  match q.year with
  | none => true
  | some y => byMonth s y a.code.number q.day a.code

def checkFirst (s : Civil.System) (xs : List Period) (a : Entry) (q : Query) :=
  TagOrder.ordinary (args s a q) && matching s a q &&
    (resolve xs a.code q.day 1972).isSome

def checkRow (s : Civil.System) (xs : List Period) (k : Kind) (a : Entry) :=
  let d := k.days a
  k.admits a && TagOrder.ordinary (rowFields k a) &&
    k.before.all (checkFirst s xs a) &&
    TagOrder.ordinary (args s a (point d)) && TagOrder.ordinary (args s a (point (d+1))) &&
    decide (d = cap s a.code) && (resolve xs a.code d (firstYear a)).isSome

end JsProof.Test262.TemporalMonthCap
