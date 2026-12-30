import Test262TemporalMonthBoundModel

/-!
Decode both digits, including 14 and 15. An optional L is only
accepted in the terminal position. Re-encoding binds the literal to the
calendar check without truncation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthBound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric allRead)
open Objects.Intl
open GeneratorMeta (ascii key)
open TemporalLex (Reader take arrow name string)

def decode : Text → Option Code
  | 77::a::b::rest =>
    let c : Code := ⟨(a-48)*10 + (b-48),!rest.isEmpty⟩
    if wellFormed c ∧ ascii c.text = 77::a::b::rest then some c else none
  | _ => none

theorem decoded {str : Text} {c : Code} (ok : decode str = some c) :
    wellFormed c ∧ ascii c.text = str := by
  unfold decode at ok
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok; assumption
    · cases ok
  · cases ok

def options (mode : Mode) (ts : Tokens) :=
  if mode = .implicit then some ts
  else take [.comma,.lc,.word "overflow",.colon,.str (ascii mode.word),.rc] ts

def start (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  take [.lc,.word "Temporal",.dot,.word "PlainMonthDay",.dot,.word "from",.lp,.lc] (← arrow t)

end JsProof.Test262.TemporalMonthBound
