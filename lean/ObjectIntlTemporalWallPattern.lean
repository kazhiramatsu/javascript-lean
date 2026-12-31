import ObjectIntlTemporalWallFind
import ObjectIntlTemporalWallText
import ObjectIntlTemporalEraPrefix

/-!
US English Gregorian short date and short time. The interval
separator has thin spaces around an en dash. Keep the source values
for range callbacks. In addition to plain UTC arithmetic, expose an
explicit counterfactual that shifts the two civil gaps forward. It
makes no claim about an engine's internal mechanism.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWall
open NumberSpan (Item Origin)
open Values (Text)
open Options (ascii)
open TemporalEra (decimal)

inductive Model where
  | wall | shift
  deriving Repr, Lean.ToExpr, DecidableEq

def moved (z : City) (s : Shape) (c : City) : Dates.Parts :=
  let base := civil s c
  match z,s,c with
  | .apia,.dateTime,.apia | .apia,.date,.apia => {base with day:=base.day+1}
  | .la,.dateTime,.la => {base with hour:=base.hour+1}
  | _,_,_ => base

def advance (z : City) (s : Shape) (c : City) : Int :=
  match z,s,c with
  | .apia,.dateTime,.apia | .apia,.date,.apia => 86400000
  | .la,.dateTime,.la => 3600000
  | _,_,_ => 0

theorem shifted (z s c) :
    DatePrimitive.millis (moved z s c) = DatePrimitive.millis (civil s c) + advance z s c := by
  cases z <;> cases s <;> cases c <;> kernel_rfl

def reading : Model → City → Shape → City → Dates.Parts
  | .wall,_,s,c => civil s c
  | .shift,z,s,c => moved z s c

def two (n : Nat) := if n < 10 then 48::decimal n else decimal n
def part (origin : Origin) (kind : String) (v : Text) : Item := ⟨ascii kind,v,origin⟩

def calendar (p : Dates.Parts) (o : Origin) : List Item :=
  [part o "month" (decimal (p.month.toNat+1)),part o "literal" (ascii "/"),
   part o "day" (decimal p.day.toNat),part o "literal" (ascii "/"),
   part o "year" (two (p.year.toNat%100))]

def hour (p : Dates.Parts) (o : Origin) : List Item :=
  [part o "hour" (decimal ((p.hour.toNat+11)%12+1)),part o "literal" (ascii ":"),
   part o "minute" (two p.minute.toNat),part o "literal" (ascii " "),
   part o "dayPeriod" (ascii (if p.hour < 12 then "AM" else "PM"))]

def block (m : Model) (s : Site) (c : City) (o : Origin) : List Item :=
  let p := reading m s.city s.kind c
  match s.kind with
  | .date => calendar p o
  | .time => hour p o
  | .dateTime => calendar p o ++ part o "literal" (ascii ", ") :: hour p o

def separator : Item := part .shared "literal" [0x2009,0x2013,0x2009]

def rows (m : Model) (pair : Bool) (s : Site) :=
  if pair then block m s .apia .start ++ separator :: block m s .la .finish
  else block m s s.city .shared

def render : List Item → Text
  | [] => []
  | x::xs => x.value ++ render xs

def text (m pair s) := render (rows m pair s)

theorem small (m pair s) : (rows m pair s).length ≤ Arrays.maxLength := by
  cases m <;> cases pair <;> cases s <;> decide +kernel

theorem selected (pair : Bool) (s : Site) : find pair s.city (rows .wall pair s) = some s.desired := by
  cases pair <;> cases s <;> kernel_rfl

theorem correct (pair s) :
    Search (heap pair (rows .wall pair s)) pair s.city 0 (rows .wall pair s) (some s.desired) :=
  by rw [← selected pair s];exact ordered s.city pair (small .wall pair s)

end JsProof.Objects.Intl.TemporalWall
