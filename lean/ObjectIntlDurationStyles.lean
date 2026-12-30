import ObjectIntlDurationInput

/-!
ECMA-402 (2026) §§13.1.1, 13.5.6 and 13.5.6.2.
Table 20 admits numeric labels only at time units strictly below days.
"fractional" is an internal style, never a valid source option.
The locale's TwoDigitHours bit is independent of all source options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Styles
open Values (Text)
open Options (ascii)

inductive Form where
  | long | short | narrow | digital | numeric | twoDigit | fractional
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.name : Form → String
  | .long => "long"
  | .short => "short"
  | .narrow => "narrow"
  | .digital => "digital"
  | .numeric => "numeric"
  | .twoDigit => "2-digit"
  | .fractional => "fractional"

def Form.publicName : Form → String
  | .fractional => "numeric"
  | f => f.name

def ordinary : List Form := [.long,.short,.narrow]
def styles := ordinary ++ [.digital]
def ordered : List Axis :=
  [.years,.months,.weeks,.days,.hours,.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]

def subsecond : Axis → Bool
  | .milliseconds | .microseconds | .nanoseconds => true
  | _ => false

def clock : Axis → Bool
  | .hours | .minutes | .seconds => true
  | _ => false

def options (k : Axis) : List Form :=
  if clock k then ordinary ++ [.numeric,.twoDigit]
  else if subsecond k then ordinary ++ [.numeric]
  else ordinary

def digitalBase (k : Axis) : Form :=
  if clock k || subsecond k then .numeric else .short

def continued : Axis → Bool
  | .hours | .minutes | .seconds | .milliseconds | .microseconds => true
  | _ => false

def numeric : Form → Bool
  | .numeric | .twoDigit => true
  | _ => false

def adjust (k : Axis) := k == .minutes || k == .seconds
def follows (prev : Option Form) := prev.any (fun f => numeric f || f == .fractional)

inductive Display where
  | auto | always
  deriving Repr, Lean.ToExpr, DecidableEq

def Display.name : Display → String
  | .auto => "auto"
  | .always => "always"

structure Setting where
  style : Form
  display : Display
  deriving Repr, Lean.ToExpr, DecidableEq

def defaults (base : Form) (prev : Option Form) (k : Axis) (supplied : Option Form) : Setting :=
  match supplied with
  | some f => ⟨f,.always⟩
  | none =>
    if base = .digital then ⟨digitalBase k,if clock k then .always else .auto⟩
    else if follows prev then ⟨.numeric,if adjust k then .always else .auto⟩
    else ⟨base,.auto⟩

def internal (k : Axis) (r : Setting) :=
  if r.style = .numeric ∧ subsecond k then Setting.mk .fractional .auto else r

def prepare (base : Form) (prev : Option Form) (k : Axis)
    (supplied : Option Form) (display : Option Display) : Setting :=
  let picked := internal k (defaults base prev k supplied)
  {picked with display:=display.getD picked.display}

def valid (prev : Option Form) (r : Setting) :=
  !(r.display == .always && r.style == .fractional) &&
    !(prev == some .fractional && r.style != .fractional) &&
    !(prev.any numeric && !(numeric r.style || r.style == .fractional))

def finish (two : Bool) (prev : Option Form) (k : Axis) (r : Setting) :=
  if k == .hours && two || adjust k && prev.any numeric then
    {r with style:=Form.twoDigit}
  else r

def get (two : Bool) (base : Form) (prev : Option Form) (k : Axis)
    (supplied : Option Form) (display : Option Display) : Option Setting :=
  let choice := prepare base prev k supplied display
  if valid prev choice then some (finish two prev k choice) else none

theorem get_iff {two base prev k supplied display r} :
    get two base prev k supplied display = some r ↔
      valid prev (prepare base prev k supplied display) = true ∧
      finish two prev k (prepare base prev k supplied display) = r := by
  rw [get]
  dsimp only
  split
  · next h => exact ⟨fun hit => ⟨h,Option.some.inj hit⟩,fun ok => congrArg some ok.2⟩
  · next h => exact ⟨fun e => (by cases e),fun ok => False.elim (h ok.1)⟩

theorem fractional_never_always (prev : Option Form) : valid prev ⟨.fractional,.always⟩ = false := rfl

theorem followup {prev : Option Form} (prior : prev.any numeric = true)
    (two : Bool) (r : Setting) :
    (finish two prev .minutes r).style = .twoDigit ∧
    (finish two prev .seconds r).style = .twoDigit := by
  rw [finish,finish,prior]
  exact ⟨rfl,rfl⟩

theorem forced (r : Setting) (prev : Option Form) : (finish true prev .hours r).style = .twoDigit := rfl

end JsProof.Objects.Intl.Duration.Styles
