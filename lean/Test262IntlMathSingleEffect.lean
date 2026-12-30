import Test262IntlMathRangeCheck
import Test262IntlLanguageTagsLoop
import Test262SymbolIdentity
import ObjectIntlMathSingle
import Test262Reflexivity

/-!
An own @@toPrimitive is installed by ordinary [[Set]]. Its number-hint branch increments the lexical Number cell before returning it. The next argument is read from that updated cell. The Symbol path cannot invoke the formatting continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathSingle
open Values Objects


open Intl.MathSingle
open IntlRangeErrors (Setup)
open Intl.MathRange (Amount Converted convert_iff)
open Conversion.Exotic (argument)
open IntlLanguageTags (increment increases)
abbrev World := Heap Number

def sym := Symbols.Constant.toPrimitive.id
def dummy := Objects.Value.object 1
def arrow := Objects.Value.object 2
def num (n : Number) := Objects.Value.primitive (.number n)
def initial : World := ⟨[{}, {prototype:=some 0}, {}],.ofNat 0⟩
def installed : Object := (Object.mk (some 0) true []).put (.symbol sym) (.fresh arrow)
def readyAt (n : Nat) : World := ⟨[{},installed,{}],.ofNat n⟩

def invoke (h : World) (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option (Outcome Number Objects.Value) := do
  guard (fn = arrow ∧ receiver = dummy)
  let [hint] := args | none
  if hint = .primitive (.text (Intl.Options.ascii "number")) then
    let next ← increment h.extra
    return (.normal (num next),{h with extra:=next})
  return (.normal (num .nan),h)

def noCall : Calls Number := fun _ _ _ h => (.typeError,h)

def ops : Strings.Ops Number where
  codec := IntlLocaleRange.codec
  conversion := {
    get := fun h i k => Objects.get noCall h i k (.object i) 2
    callable := fun _ f => decide (f = arrow)
    call := invoke }
  toPrimitive := sym
  isRegExp := fun _ _ => none

abbrev Sent (parts : Bool) :=
  Received parts Setup.number.slots Setup.number.receiver ops

theorem sent {h t : World} {vs a} (parts)
    (v : Converted ops h (vs.headD .undef) (.normal a,t)) :
    Sent parts h vs a t :=
  received Setup.number.prepared.brand v parts

theorem scalar {x : Datum} {a} (parts) (h : World)
    (ok : IntlMathRange.amount IntlLocaleRange.codec x = some a) :
    Sent parts h [.primitive x] a h :=
  sent parts (IntlMathRange.amount_ok (ops:=ops) ok h)

theorem increments {i : Nat} (small : i+1 ≤ 2^53) :
    invoke (readyAt i) arrow dummy [argument (some .number)] =
      some (.normal (num (.ofNat (i+1))),readyAt (i+1)) := by
  change (increment (.ofNat i)).bind _ = _
  rw [increases small];rfl

def Rejects (parts : Bool) (h : World) :=
  ∀ id (A : Type) (k : Amount → World → Option (Outcome Number A)),
    run parts Setup.number.slots Setup.number.receiver ops h [.symbol id] k = some (.typeError,h)

structure Counted (parts : Bool) : Prop where
  assignment : set noCall initial 1 (.symbol sym) arrow dummy 2 = some (.normal true,readyAt 0)
  lookup : Get noCall (readyAt 0) 1 (.symbol sym) dummy 2 (.normal arrow,readyAt 0)
  hint : invoke (readyAt 0) arrow dummy [argument (some .number)] =
      some (.normal (num (.ofNat 1)),readyAt 1)
  different : invoke (readyAt 0) arrow dummy [argument (some .string)] =
      some (.normal (num .nan),readyAt 0)
  evaluated : Sent parts (readyAt 0) [dummy] (.integer 1) (readyAt 1)
  read : Sent parts (readyAt 1) [num (readyAt 1).extra] (.integer 1) (readyAt 1)
  one : (readyAt 1).extra = .ofNat 1
  symbols : Rejects parts (readyAt 1)

theorem counted (parts : Bool) : Counted parts := by
  refine ⟨rfl,⟨_,.own (o:=installed) rfl rfl,.data⟩,increments (by decide),
    rfl,sent parts (convert_iff.mp ?_),sent parts (convert_iff.mp ?_),rfl,
    fun id _ k => rejected Setup.number.prepared.brand parts id k⟩
  · kernel_rfl
  · kernel_rfl

end JsProof.Test262.IntlMathSingle
