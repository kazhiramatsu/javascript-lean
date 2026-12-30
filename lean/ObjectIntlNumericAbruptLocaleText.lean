import ObjectIntlNumericAbruptRequest
import ObjectIntlArrayValue
import Test262NumberText
import Test262Reflexivity

/-!
Diagnostic + conversion for each literal locale argument. The default hint tries the inherited valueOf, then Array.prototype.toString. Its dispatch performs a new Get of join and joins the singleton through ordinary element access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumericAbrupt
open Values (Text)
open Locales (text)
open Options (ascii)
open Options.Vector (prototype)
open Conversion (valueOfKey)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000

def BadLocale.message : BadLocale → Text
  | .null => ascii "null"
  | .nan => ascii "NaN"
  | .short => ascii "i"
  | .underscore => ascii "de_DE"

def BadLocale.values : BadLocale → List Value
  | .null => []
  | .nan => [.primitive (.number .nan)]
  | b => [text b.message]

def BadLocale.value : BadLocale → Value
  | .null => .primitive .null
  | _ => .object 4

def BadLocale.output : BadLocale → Value
  | .null => .primitive .null
  | b => text b.message

namespace Message
abbrev Store := Heap Unit
def parent : Object := {properties:=[(valueOfKey,.data (.object 5) true false true)]}

def memory (x : BadLocale) : Store :=
  ⟨[parent,prototype,{},{},ArrayCallback.Dense.buffer (some 1) x.values,{}],()⟩

def strings : Strings.Ops Unit :=
  {Options.Range.ops with codec:={Options.Range.codec with number:=Test262.NumberText.render}}
def joining : ArrayJoin.Ops Unit := ⟨Options.Vector.base,Strings.toText strings⟩
def dispatch : ArrayJoin.Dispatch Unit where
  base := Options.Vector.base
  callable _ fn := decide (fn = .object 2)
  intrinsic := .object 0
  call h fn self args :=
    match fn,self,args with
    | .object 2,.object 4,[] =>
      (ArrayJoin.invoke joining h (.object 4) .undef 2).map (Outcome.map text)
    | _,_,_ => none

def convert : Conversion.Operations Unit where
  get h i k := get Options.Coercion.reject h i k (.object i) 3
  callable _ fn := decide (fn = .object 3 ∨ fn = .object 5)
  call h fn self args :=
    match fn,self,args with
    | .object 5,.object 4,[] => some (.normal self,h)
    | .object 3,.object 4,[] => ArrayJoin.stringify dispatch h (.object 4)
    | _,_,_ => none

structure Interpolated (x : BadLocale) : Prop where
  primitive : Conversion.Exotic.Converts convert 11 (memory x) none x.value
    (.normal x.output,memory x)
  result : strings.codec.asText x.output = some (.normal x.message)
  dispatched : x ≠ .null → ArrayJoin.Stringifies dispatch (memory x) (.object 4)
    (.normal x.output,memory x)
  joined : x ≠ .null → ArrayJoin.invoke joining (memory x) (.object 4) .undef 2 =
    some (.normal x.message,memory x)

theorem interpolated (x) : Interpolated x := by
  refine ⟨Conversion.Exotic.run_iff.mp ?_,?_,?_,?_⟩
  · cases x <;> kernel_rfl
  · cases x <;> kernel_rfl
  · intro array
    apply ArrayJoin.stringify_iff.mp
    cases x <;> first | exact False.elim (array rfl) | kernel_rfl
  · intro array
    cases x <;> first | exact False.elim (array rfl) | kernel_rfl
end Message

end JsProof.Objects.Intl.NumericAbrupt
