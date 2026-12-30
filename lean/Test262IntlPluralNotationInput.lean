import Test262Reflexivity
import ObjectIntlPluralNotation

/-!
Build the precise option bags, including the difference between a missing field and an explicitly supplied undefined. Both choose the fallback. Resolving compactDisplay remains conditional on compact notation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralNotation
open Values Objects


open Objects.Intl
open PluralNotation
open Options (ascii)
open OptionsProjected (Form)
open Options.Record (Bag)
open ResultTable (text)

inductive Selector where
  | long | short | undef | omit
  deriving Lean.ToExpr, DecidableEq, Repr

def Selector.name : Selector → String
  | .long => "long"
  | _ => "short"

def Selector.pairs : Selector → Bag
  | .omit => []
  | .undef => [("compactDisplay",.undef)]
  | x => [("compactDisplay",text x.name)]

structure Query where
  «notation» : Form
  compact : Selector
  deriving Lean.ToExpr, DecidableEq, Repr

def Query.bag (q : Query) : Bag :=
  q.compact.pairs ++ if q.notation = .undef then [] else [("notation",q.notation.value)]

def Query.expected (q : Query) :=
  if q.notation = .compact then some (text q.compact.name) else none

def Query.ok (q : Query) :=
  check q.bag (ascii q.notation.tag) (ascii q.compact.name) q.expected

def Query.Good (q : Query) :=
  Correct q.bag (ascii q.notation.tag) (ascii q.compact.name) q.expected

def mixed : List Query :=
  ([.long,.short] : List Selector).flatMap fun x => [⟨.compact,x⟩,⟨.undef,x⟩]

def hidden : List Query :=
  ([.standard,.scientific,.engineering] : List Form).flatMap fun f =>
    ([.long,.short,.undef] : List Selector).map fun x => ⟨f,x⟩

def trials : List Query := mixed ++ hidden ++ [⟨.compact,.omit⟩,⟨.undef,.omit⟩]

def legal : List Form := [.standard,.compact,.scientific,.engineering]

theorem each (q : Query) : q.Good := by
  apply correct
  cases q with
  | mk form display => cases form <;> cases display <;> kernel_rfl

theorem compact_iff (q : Query) : q.expected.isSome = true ↔ q.notation = .compact := by
  rw [Query.expected]
  split
  · next yes => exact ⟨fun _ => yes,fun _ => rfl⟩
  · next different => exact ⟨fun impossible => (by cases impossible),fun bad => False.elim (different bad)⟩

end JsProof.Test262.IntlPluralNotation
