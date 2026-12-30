import ObjectIntlDurationSpelling
import ObjectIntlDurationAccessor

/-!
Operational projection of the pinned testIntl.js partitionDurationFormatPattern loop. The helper sees public fields, combines seconds through a decimal string, appends separators to the previous group and checks minutes using later raw values. Other fractional widths are refused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Options (ascii)
open Styles (Form Setting)
open Compound.Power (Engine ExactAt)
namespace Helper

structure State where
  reverse : List Group := []
  needSeparator : Bool := false
  displaySign : Bool := true

def push (r : State) (call : NumberCall) : Option State := do
  if r.needSeparator then
    let last::earlier := r.reverse | none
    return ⟨(last ++ [.separator (ascii ":"),.number call])::earlier,true,false⟩
  return ⟨[Piece.number call]::r.reverse,call.style == .numeric || call.style == .twoDigit,false⟩

def required (s : Styles.Slots) (d : Record) (k : Axis) (r : State) :=
  k == .minutes && r.needSeparator && ((setting s .seconds).display == .always ||
    decide (d.seconds ≠ 0) || lower d)

def decimalRow (s : Styles.Slots) (k : Axis) : Bool :=
  match k with
  | .seconds => (setting s .milliseconds).style == .numeric
  | .milliseconds => (setting s .microseconds).style == .numeric
  | .microseconds => (setting s .nanoseconds).style == .numeric
  | _ => false

def append (s : Styles.Slots) (d : Record) (k : Axis) (v : Int)
    (fractional : Bool) (r : State) : Option State :=
  let p := setting s k
  -- String "0" would not be strictly equal to Number 0.
  let zero := decide (v = 0) && !(fractional && lower d)
  if !zero || p.display != .auto || required s d k r then
    let sign := r.displaySign && zero && table.any (fun j => decide (amount d j < 0))
    let precision := if fractional then some (s.fraction.getD 0,s.fraction.getD 9) else none
    push r ⟨singular k,p.style,v,sign,!r.displaySign,precision⟩
  else some r

def run (s : Styles.Slots) (d : Record) (dec : Option Int) :
    List Axis → State → Option State
  | [],r => some r
  | k::ks,r => do
    if decimalRow s k then
      guard (k = .seconds)
      append s d k (← dec) true r
    else
      let next ← append s d k (amount d k * 1000000000) false r
      run s d dec ks next

def plan (s : Styles.Slots) (d : Record) (dec : Option Int) : Option Plan := do
  let end_ ← run s d dec table {}
  return ⟨if s.base = .digital then Form.short else s.base,end_.reverse.reverse⟩

def power (s : Styles.Slots) (d : Record) := decimalRow s .seconds && lower d

def projected (s : Styles.Slots) (d : Record) : Option Plan :=
  plan s d (if decimalRow s .seconds then secondsAt billion d else none)

def evaluate (e : Engine) (s : Styles.Slots) (d : Record) : Option Plan :=
  plan s d (if decimalRow s .seconds then engineAt e d else none)

theorem matches_engine {s : Styles.Slots} {d : Record} {e : Engine}
    (ok : power s d = true → ExactAt e 10 9) : evaluate e s d = projected s d := by
  rw [evaluate,projected]
  cases x : decimalRow s .seconds with
  | false => rfl
  | true =>
    have y : lower d = true → ExactAt e 10 9 := by
      intro active
      apply ok
      rw [power,x,active];rfl
    rw [scaleOK y]

end Helper

end JsProof.Objects.Intl.Duration.Render
