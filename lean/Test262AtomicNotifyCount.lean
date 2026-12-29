import Test262AtomicNotifyQueue
import ObjectTag
import ObjectToPrimitive
import Test262NumericTextRules
import Test262Reflexivity

/-!
Undefined and an omitted count bypass numeric conversion. The ordinary
object argument has a non-callable valueOf. Its inherited toString reads
@@toStringTag and falls back to the built-in Object tag before ToNumber.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicNotify
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open Objects.ArraySearch (truncate)

open Objects (Object Key Heap Calls)

inductive Event where
  | exotic | valueOf | toString | call (thisValue : Objects.Value) (args : List Objects.Value) | tag
  deriving Repr, DecidableEq

abbrev Store := Heap (List Event)

def symbol : Key := .symbol 1

/-- Only the relevant intrinsic data and ordinary chain are present.
The literal shadows Object.prototype.valueOf with a Number property. -/
def realm : Store :=
  { extra := []
    nodes := [
      { properties := [(Objects.Conversion.toStringKey,.data (.object 2) true false true),
                       (Objects.Conversion.valueOfKey,.data (.object 3) true false true)] },
      { prototype := some 0
        properties := [(Objects.Conversion.valueOfKey,.fresh (.primitive (.number (.ofNat 8))))] },
      {},{} ] }

def native : Calls (List Event) := fun _ _ _ h => (.typeError,h)

def inspect (h : Store) (i : Nat) (key : Key) :=
  let action := if key = symbol then Event.exotic else
    if key = Objects.Conversion.valueOfKey then .valueOf else
    if key = Objects.Conversion.toStringKey then .toString else .tag
  Objects.get native {h with extra := h.extra ++ [action]} i key (.object i) 2

def ops : Objects.Conversion.Operations (List Event) where
  get := inspect
  callable := fun _ v => decide (v = .object 2 ∨ v = .object 3)
  call := fun h method receiver args => do
    guard (method = .object 2 ∧ receiver = .object 1 ∧ args = [])
    let h := {h with extra := h.extra ++ [.call receiver args]}
    let (.normal tag,t) ← inspect h 1 Objects.Tagging.tagKey | none
    pure (.normal (Objects.Tagging.render (Objects.Tagging.builtin false {}) tag),t)

def source := {realm with extra := [Event.exotic]}
def history : List Event := [.exotic,.valueOf,.toString,.call (.object 1) [],.tag]
def label := ascii "[object Object]"

def primitive : Option (Text × List Event) := do
  let (.normal (.primitive .undef),h) ← inspect realm 1 symbol | none
  let (.normal (.primitive (.text text)),t) ← Objects.Conversion.ordinary ops h 1 .number | none
  pure (text,t.extra)

theorem called :
    inspect realm 1 symbol = some (.normal .undef,source) ∧
    Objects.Conversion.Ordinary ops source 1 .number
      (.normal (.primitive (.text label)),{realm with extra := history}) ∧
    primitive = some (label,history) := ⟨rfl,Objects.Conversion.ordinary_iff.mp rfl,rfl⟩

inductive Argument where
  | missing | undefined | infinity | negative | digits | masked | nan
  deriving Lean.ToExpr, Repr, DecidableEq

def convert : Argument → Option (Count × List Event)
  | .missing | .undefined => some (.unlimited,[])
  | .infinity => some (normalize .posInfinity,[])
  | .negative => some (normalize (.ofInt (-3)),[])
  | .digits => do
    let n ← NumericText.toNumber (ascii "33")
    pure (normalize n,[])
  | .masked => do
    let (s,log) ← primitive
    let n ← NumericText.toNumber s
    pure (normalize n,log)
  | .nan => some (normalize .nan,[])

theorem digits :
    NumericText.Converts (ascii "33") (.ofNat 33) ∧
    convert .digits = some (.finite 33,[]) :=
  ⟨(NumericText.toNumber_iff _ _).mp (by kernel_rfl),by kernel_rfl⟩

theorem fallback :
    NumericText.Converts label .nan ∧ convert .masked = some (.finite 0,history) :=
  ⟨(NumericText.toNumber_iff _ _).mp (by kernel_rfl),by kernel_rfl⟩

theorem convert_total (a : Argument) : ∃ c log, convert a = some (c,log) := by
  cases a <;> exact ⟨_,_,rfl⟩

end JsProof.Test262.AtomicNotify
