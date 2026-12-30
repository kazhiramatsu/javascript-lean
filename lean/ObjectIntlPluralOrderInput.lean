import ObjectIntlResultSlots
import ObjectIntlDigitsLiteral
import ObjectIntlDigitsRules
import ObjectAssignOrdinary
import Test262Reflexivity

/-!
The two compact NumberFormat options are merged by ordinary Object.assign.
The three PluralRules literals go through SetNumberFormatDigitOptions.
Compact notation with no bounds instead selects the more-precision
fallback and defines both pairs of slots. No currency digit data is read
by the projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralOrder
open ResultTable (num text)
open Digits.Access (Entries literal peek)

inductive Cell where
  | currency | unit | blank | significant | fraction
  deriving Repr, DecidableEq, Lean.ToExpr

def Cell.number : Cell → Bool
  | .currency | .unit => true
  | _ => false

def Cell.options : Cell → Entries
  | .currency => [("style",text "currency"),("currency",text "XTS")]
  | .unit => [("style",text "unit"),("unit",text "percent")]
  | .blank => []
  | .fraction => [("minimumFractionDigits",num 3)]
  | .significant => [("minimumSignificantDigits",num 3)]

def base : Entries := [("notation",text "compact")]

def Cell.merged (c : Cell) := literal ((if c.number then base else []) ++ c.options)

def Cell.heap (c : Cell) : Heap Unit :=
  ⟨[{},literal [],literal base,literal c.options],()⟩

def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem assigned (c : Cell) (active : c.number = true) :
    ∃ out, Assign.Assigns (Assign.ordinary noCall) c.heap (.object 1) [.object 2,.object 3] out ∧
      out.result = .normal (.object 1) ∧ out.heap.node 1 = some c.merged ∧
      out.heap.node 2 = some (literal base) ∧ out.heap.node 3 = some (literal c.options) := by
  cases c <;> try cases active
  all_goals refine ⟨_,Assign.assigns_iff.mp rfl,rfl,?_,rfl,rfl⟩ <;> kernel_rfl

def Cell.input : Cell → Digits.Input
  | .significant => { first := some (.ofNat 3) }
  | .fraction => { low := some (.ofNat 3) }
  | _ => {}

def fallback : Digits.Parts := ⟨some ⟨0,0⟩,some ⟨1,2⟩,1,.more⟩

def Cell.parts (c : Cell) :=
  if c.number then fallback else c.input.parts .decimal

inductive Populated (c : Cell) : Digits.Parts → Prop where
  | standard : c.number = false → peek c.merged "notation" = .undef →
      Digits.Evaluated c.input .decimal (.ok parts) → Populated c parts
  | compact : c.number = true → peek c.merged "notation" = text "compact" →
      c.input = {} → Populated c fallback

theorem configured (c : Cell) :
    Digits.Access.Read c.merged c.input ∧ Populated c c.parts := by
  refine ⟨Digits.Access.interpreted ?_,?_⟩
  · cases c <;> kernel_rfl
  · cases c
    · exact .compact rfl rfl rfl
    · exact .compact rfl rfl rfl
    all_goals exact .standard rfl rfl (Digits.evaluated (by kernel_rfl))

end JsProof.Objects.Intl.PluralOrder
