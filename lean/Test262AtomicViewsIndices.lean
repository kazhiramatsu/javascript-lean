import Test262AtomicViewsLayout
import Test262AtomicNotifyCount
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Eleven index generators from the authenticated testAtomics.js. ToIndex runs
on each use of the generated value, independently of property key conversion.
The receiver remains the same and the supported hooks do not mutate it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Objects (Value Key)
open AtomicNotify (Store inspect symbol)

inductive Shape where
  | password | callFirst | callSecond
  deriving DecidableEq, Repr, Lean.ToExpr

def properties : Shape → List (Key × Objects.Descriptor)
  | .password => [(.string (ascii "password"),.fresh (.primitive (.text (ascii "qumquat"))))]
  | .callFirst => [(Objects.Conversion.valueOfKey,.fresh (.object 4))]
  | .callSecond => [(Objects.Conversion.toStringKey,.fresh (.object 5)),
      (Objects.Conversion.valueOfKey,.fresh (.primitive (.flag false)))]

def realm (shape : Shape) : Store :=
  {extra := []
   nodes := [
      { properties := [(Objects.Conversion.toStringKey,.data (.object 2) true false true),
                       (Objects.Conversion.valueOfKey,.data (.object 3) true false true)] },
      { prototype := some 0, properties := properties shape },{},{},{},{} ]}

def ops : Objects.Conversion.Operations (List AtomicNotify.Event) where
  get := inspect
  callable := fun _ v => match v with
    | .object i => decide (2 ≤ i ∧ i ≤ 5)
    | _ => false
  call := fun h method receiver args => do
    guard (receiver = .object 1 ∧ args = [])
    let t := {h with extra := h.extra ++ [.call receiver args]}
    match method with
    | .object 2 =>
      let (.normal tag,k) ← inspect t 1 Objects.Tagging.tagKey | none
      pure (.normal (Objects.Tagging.render (Objects.Tagging.builtin false {}) tag),k)
    | .object 3 => pure (.normal receiver,t)
    | .object 4 => pure (.normal (.primitive (.number .posZero)),t)
    | .object 5 => pure (.normal (.primitive (.text [48])),t)
    | _ => none

def converted (s : Shape) : Option (Number × List AtomicNotify.Event) := do
  let (.normal (.primitive .undef),h) ← inspect (realm s) 1 symbol | none
  let (.normal (.primitive v),k) ← Objects.Conversion.ordinary ops h 1 .number | none
  let n ← match v with
    | .number x => some x
    | .text t => NumericText.toNumber t
    | _ => none
  pure (n,k.extra)

def call : AtomicNotify.Event := .call (.object 1) []

theorem password :
    converted .password =
      some (.nan,[.exotic,.valueOf,call,.toString,call,.tag]) := by kernel_rfl

theorem first :
    converted .callFirst = some (.posZero,[.exotic,.valueOf,call]) := by kernel_rfl

theorem second :
    converted .callSecond = some (.posZero,[.exotic,.valueOf,.toString,call]) := by kernel_rfl

inductive Generator where
  | negativeZero | minusText | missing | nan | half | halfText | fraction
  | object (shape : Shape)
  | last
  deriving Lean.ToExpr, Repr, DecidableEq

def generators : List Generator := [.negativeZero,.minusText,.missing,.nan,.half,
  .halfText,.fraction,.object .password,.last,.object .callFirst,.object .callSecond]

def Generator.raw : Generator → Option Number
  | .negativeZero => Compound.ArithmeticNumber.quotient .posZero (.ofInt (-1))
  | .minusText => NumericText.toNumber (ascii "-0")
  | .missing | .nan => some .nan
  | .half => Decimal.ofRatio false 1 2
  | .halfText => NumericText.toNumber (ascii "0.5")
  | .fraction => Decimal.ofRatio true 9 10
  | .object s => (converted s).map Prod.fst
  | .last => Compound.ArithmeticNumber.sum (.ofNat 20) (.ofInt (-1))

def Generator.index : Generator → Nat
  | .last => 19
  | _ => 0

theorem Generator.bound (g : Generator) : g.index < 20 := by cases g <;> exact of_decide_eq_true rfl

theorem Generator.indexed (g : Generator) :
    g.raw.map AtomicAccess.numberIndex = some (.ok g.index) := by
  cases g with
  | object s => cases s <;> kernel_rfl
  | _ => kernel_rfl

theorem Generator.reused (g : Generator) (integer : lane e = true) (step : Step)
    (value : Scalar) :
    ∃ n, g.raw = some n ∧ AtomicAccess.numberIndex n = .ok g.index ∧
      ∀ op ∈ [Step.write true value,step],
        AtomicAccess.access op.operation ⟨some (layout e true),true⟩ (indexOf n) () =
          (.ok ⟨layout e true,g.index,g.index*e.bytes+32⟩,()) := by
  have found := g.indexed
  cases raw : g.raw <;> rw [raw] at found
  · cases found
  have actual := Option.some.inj found
  exact ⟨_,rfl,actual,fun op _ => accessible op integer actual g.bound⟩

end JsProof.Test262.AtomicViews
