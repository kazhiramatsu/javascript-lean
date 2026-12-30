import ObjectIntlDigitsSequence
import ObjectIntlDigitsLiteral
import ObjectArrayDescriptor
import ObjectIntlLocaleList

/-!
ECMA-402 §16.1.2 retrieves both pairs of options even though the
final digit selection may use only one. A guard inside a getter is
evaluated against the flags left by the preceding Get. The other
mode records two actual Array.prototype.push element definitions.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Getters
open Values (Text)
open Options (ascii field)
open Locales (text)
open ArrayCallback.Dense (buffer)
open Intl.Digits.Sequence (Trace stay)
inductive Mode where
  | fraction | significant
  deriving Repr, Lean.ToExpr, DecidableEq

def Mode.low : Mode → String
  | .fraction => "minimumFractionDigits"
  | .significant => "minimumSignificantDigits"
def Mode.high : Mode → String
  | .fraction => "maximumFractionDigits"
  | .significant => "maximumSignificantDigits"

structure Flags where
  first : Bool := false
  last : Bool := false
  log : List Text := []

abbrev Store := Heap Flags
def one := ArrayCallback.indexValue 1
def zero : Object := {prototype:=some 0}
def descriptor (m : Mode) (fn : Nat) :=
  let shown := decide (m = .fraction)
  Descriptor.accessor (some fn) none shown shown

def low (m : Mode) := zero.put (field m.low) (descriptor m 2)
def bag (m : Mode) := (low m).put (field m.high) (descriptor m 3)
def initial (m : Mode) : Store := ⟨[{},bag m,{},{},{},buffer (some 0) []],{}⟩
def row (names : List Text) := buffer (some 0) (names.map text)

def record (h : Store) (x : String) : Outcome Flags Value :=
  let names := h.extra.log ++ [ascii x]
  (.normal .undef,{(h.setNode 5 (row names)) with extra:={log:=names}})

def call (m : Mode) : Calls Flags := fun fn self args h =>
  if self = .object 1 ∧ args = [] then
    match m,fn with
    | .fraction,2 => record h m.low
    | .fraction,3 => record h m.high
    | .significant,2 =>
      if h.extra.first || h.extra.last then (.throwValue (.object 4),h)
      else (.normal one,{h with extra:={h.extra with first:=true}})
    | .significant,3 =>
      if h.extra.last then (.throwValue (.object 4),h)
      else (.normal one,{h with extra:={h.extra with last:=true}})
    | _,_ => (.typeError,h)
  else (.typeError,h)

def log := [ascii Mode.fraction.low,ascii Mode.fraction.high]

def final : Mode → Store
  | .fraction => {((initial .fraction).setNode 5 (row log)) with extra:={log:=log}}
  | .significant => {(initial .significant) with extra:={first:=true,last:=true}}

def replies (m : Mode) (k : String) :=
  if m = .significant ∧ (k = m.low ∨ k = m.high) then one else Value.undef

def input : Mode → Input
  | .fraction => {}
  | .significant => {first:=some (.ofNat 1),last:=some (.ofNat 1)}

structure Completed (m : Mode) : Prop where
  low : (bag m).own (field m.low) = some (descriptor m 2)
  high : (bag m).own (field m.high) = some (descriptor m 3)
  order : Trace (call m) stay 1 (replies m) (Options.names .number) (initial m) (final m)
  fields : Access.Read (Access.literal [("minimumFractionDigits",replies m "minimumFractionDigits"),
    ("maximumFractionDigits",replies m "maximumFractionDigits"),
    ("minimumSignificantDigits",replies m "minimumSignificantDigits"),
    ("maximumSignificantDigits",replies m "maximumSignificantDigits")]) (input m)
  initialized : Evaluated (input m) .decimal (.ok ((input m).parts .decimal))

theorem completed (m : Mode) : Completed m := by
  refine ⟨?_,?_,Sequence.traced ?_,Access.interpreted ?_,evaluated ?_⟩
  all_goals cases m <;> rfl

end JsProof.Objects.Intl.Digits.Getters
