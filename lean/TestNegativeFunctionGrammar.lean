import TestNegativeIterationLex
import TestNegativeScopeRead

/-!
Necessary conditions for Script function declarations and expressions,
object methods, arrow heads, object literal properties and selected
assignment and update expressions (ECMA-262, 2025, §§8.6.4, 13, 15).
Observations retain the grammar position. Keyword spelling is distinct
from the decoded name used by BoundNames and identifier restrictions.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

inductive Contextual where
  | asyncModifier | arrow | postfix | getMethod | setMethod | functionStart
  deriving Repr

inductive Target where
  | name | member | tag | literal | metaProperty | arrow | assigned | yielded | awaited
  | product | functionExpr | classExpr | block
  deriving Repr

inductive Simple : Target → Prop where
  | identifier : Simple .name
  | member : Simple .member

def simple : Target → Bool
  | .name | .member => true
  | _ => false

theorem simple_iff {t} : simple t = true ↔ Simple t := by
  constructor
  · intro h; cases t <;> first | constructor | cases h
  · intro h; cases h <;> rfl

inductive Property where
  | identifier | computed | number | initialized | privateName
  deriving Repr

inductive Observation where
  | rule (q : Bindings.Observation)
  | available (word : String)
  | spelled (word : Names.Spelled) (literal : String)
  | noLine (whereAt : Contextual) (hasBreak : Bool)
  | parameter (name : String) (lexical : List String)
  | superProperty (methodContext : Bool)
  | privateAccess (name : String) (declared : List String)
  | arrowRest (parens : Bool)
  | afterFunctionName (token : Char)
  | property (form : Property)
  | literalPrototypeCount (count : Nat)
  | yieldAt (position : Scopes.YieldPosition)
  | lhs (target : Target)
  | callArgument (present : Bool)
  | awaitOperand (present : Bool)
  | separatedWords (hasSeparator : Bool)
  | deleteIdentifier
  | withStatement (explicit : Bool)
  | escapeStart (c : Char)
  | firstInBody (c : Char)
  | patternSlash (present : Bool)
  | forInitial (containsIn : Bool)
  | tag (containsOptionalChain : Bool)
  deriving Repr

abbrev Facts := List Observation

inductive Allowed (strict : Bool) : Observation → Prop where
  | rule : Bindings.Allowed strict q → Allowed strict (.rule q)
  | available : Names.reserved word = false → Allowed strict (.available word)
  | spelled : word.raw literal = true → Allowed strict (.spelled word literal)
  | noLine : Allowed strict (.noLine position false)
  | parameter : name ∉ xs → Allowed strict (.parameter name xs)
  | superProperty : Allowed strict (.superProperty true)
  | privateAccess : name ∈ xs → Allowed strict (.privateAccess name xs)
  | arrowRest : Allowed strict (.arrowRest true)
  | afterFunctionName : Allowed strict (.afterFunctionName '(')
  | property : Allowed strict (.property .identifier)
  | literalPrototypeCount : n ≤ 1 → Allowed strict (.literalPrototypeCount n)
  | yieldAt : Scopes.YieldProduction p → Allowed strict (.yieldAt p)
  | lhs : Simple t → Allowed strict (.lhs t)
  | callArgument : Allowed strict (.callArgument true)
  | awaitOperand : Allowed strict (.awaitOperand true)
  | separatedWords : Allowed strict (.separatedWords true)
  | deleteIdentifier : strict = false → Allowed strict .deleteIdentifier
  | withStatement : strict = false → Allowed strict (.withStatement false)
  | escapeStart : Allowed strict (.escapeStart 'u')
  | firstInBody : c ≠ '&' → Allowed strict (.firstInBody c)
  | patternSlash : Allowed strict (.patternSlash true)
  | forInitial : Allowed strict (.forInitial false)
  | tag : Allowed strict (.tag false)

def allowed (strict : Bool) : Observation → Bool
  | .rule q => Bindings.allowed strict q
  | .available s => !Names.reserved s
  | .spelled w name => w.raw name
  | .noLine _ found => !found
  | .parameter name xs => Bindings.fresh name xs
  | .superProperty yes | .arrowRest yes | .callArgument yes | .awaitOperand yes | .separatedWords yes => yes
  | .privateAccess name xs => !Bindings.fresh name xs
  | .afterFunctionName c => decide (c = '(')
  | .property .identifier => true
  | .property _ => false
  | .literalPrototypeCount n => decide (n ≤ 1)
  | .yieldAt p => Scopes.yieldOk p
  | .lhs t => simple t
  | .deleteIdentifier => !strict
  | .withStatement localStrict => !strict && !localStrict
  | .escapeStart c => decide (c = 'u')
  | .firstInBody c => decide (c ≠ '&')
  | .patternSlash found => found
  | .forInitial containsIn => !containsIn
  | .tag chain => !chain

theorem Allowed.checked {strict q} (h : Allowed strict q) : allowed strict q = true := by
  cases h with
  | rule ok => exact ok.checked
  | available ok => rw [allowed, ok]; rfl
  | spelled ok => exact ok
  | parameter ok => exact Bindings.fresh_iff.mpr ok
  | @privateAccess xs name ok =>
    rw [allowed]
    cases found : Bindings.fresh name xs with
    | false => rfl
    | true => exact False.elim (Bindings.fresh_iff.mp found ok)
  | literalPrototypeCount ok => exact decide_eq_true ok
  | yieldAt ok => cases ok <;> rfl
  | lhs ok => exact simple_iff.mpr ok
  | deleteIdentifier no | withStatement no => cases no; rfl
  | firstInBody ok => exact decide_eq_true ok
  | _ => rfl

theorem Allowed.sloppy {q} (h : Allowed true q) : Allowed false q := by
  cases h with
  | rule ok => exact .rule ok.sloppy
  | available ok => exact .available ok
  | spelled ok => exact .spelled ok
  | parameter ok => exact .parameter ok
  | privateAccess ok => exact .privateAccess ok
  | literalPrototypeCount ok => exact .literalPrototypeCount ok
  | yieldAt ok => exact .yieldAt ok
  | lhs ok => exact .lhs ok
  | deleteIdentifier bad | withStatement bad => cases bad
  | firstInBody ok => exact .firstInBody ok
  | _ => constructor

/-- A single declaration shared by a parameter list and the directly
    enclosed lexical declarations suffices to exclude that function. -/
theorem parameter_conflict {strict name names} (found : name ∈ names) :
    ¬ Allowed strict (.parameter name names) := by
  intro ok
  cases ok with
  | parameter absent => exact absent found

theorem no_private_method {strict} : ¬ Allowed strict (.property .privateName) := by
  intro bad
  cases bad

end JsProof.Test262.Negative.FunctionErrors
