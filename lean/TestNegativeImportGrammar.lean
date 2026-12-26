/-!
Script restrictions for dynamic import. ECMA-262 §§13.3 and 13.15, plus
the source-phase and deferred-evaluation import proposals. Both extra
phases are allowed here, so lack of engine support alone is never a
reason to conclude a syntax error.

The grammar describes necessary conditions. Its arguments and member
suffixes overapproximate those in the full grammar. In particular we
do not need the runtime behavior of a rejected import or a module loader.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Imports

inductive Item where
  | expression | spread | yieldName
  deriving Repr, DecidableEq

inductive Use where
  | value | construct | assign | update
  deriving Repr, DecidableEq

structure Site where
  escaped : Bool
  selector : List String
  args : Option (List Item)
  use : Use
  member : Bool
  deriving Repr

-- import.meta cannot occur in a Script. A property of an import *result*
-- belongs in member, not in selector.
inductive Selector : List String → Prop where
  | evaluation : Selector []
  | source : Selector ["source"]
  | defer : Selector ["defer"]

inductive Expression (strict : Bool) : Item → Prop where
  | ordinary : Expression strict .expression
  | identifier : strict = false → Expression strict .yieldName

inductive Arguments (strict : Bool) : Option (List Item) → Prop where
  | one : Expression strict a → Arguments strict (some [a])
  | two : Expression strict a → Expression strict b → Arguments strict (some [a,b])

-- ImportCall is a CallExpression, not a MemberExpression for an ungrouped
-- new expression. Only a subsequent property reference is assignable.
inductive Position : Use → Bool → Prop where
  | value : Position .value member
  | assign : Position .assign true
  | update : Position .update true

structure Permitted (strict : Bool) (p : Site) : Prop where
  keyword : p.escaped = false
  selector : Selector p.selector
  arguments : Arguments strict p.args
  position : Position p.use p.member

inductive Reason where
  | escapedKeyword | phase | missingArguments | arity | spread | restrictedIdentifier
  | newExpression | assignmentTarget
  deriving Repr, DecidableEq

def selected : List String → Bool
  | [] => true
  | [s] => decide (s = "source") || decide (s = "defer")
  | _ => false

def argument (strict : Bool) : Item → Option Reason
  | .expression => none
  | .spread => some .spread
  | .yieldName => if strict then some .restrictedIdentifier else none

def arguments (strict : Bool) : Option (List Item) → Option Reason
  | none => some .missingArguments
  | some [a] => argument strict a
  | some [a,b] => argument strict a <|> argument strict b
  | _ => some .arity

def position : Use → Bool → Option Reason
  | .value, _ => none
  | .construct, _ => some .newExpression
  | .assign, true | .update, true => none
  | _, _ => some .assignmentTarget

def violation (strict : Bool) (p : Site) : Option Reason :=
  if p.escaped then some .escapedKeyword
  else if !selected p.selector then some .phase
  else arguments strict p.args <|> position p.use p.member

theorem selected_iff {ss} : selected ss = true ↔ Selector ss := by
  constructor
  · cases ss with
    | nil => exact fun _ => .evaluation
    | cons s rest =>
      cases rest with
      | nil =>
        simp only [selected,Bool.or_eq_true,decide_eq_true_eq]
        rintro (rfl | rfl)
        · exact .source
        · exact .defer
      | cons => intro h; cases h
  · intro ok; cases ok <;> rfl

theorem argument_iff {strict a} : argument strict a = none ↔ Expression strict a := by
  constructor
  · cases a with
    | expression => exact fun _ => .ordinary
    | spread => intro h; cases h
    | yieldName => cases strict with
      | false => exact fun _ => .identifier rfl
      | true => intro h; cases h
  · intro h
    cases h with
    | ordinary => rfl
    | identifier off => rw [off]; rfl

private theorem neither {a b : Option Reason} :
    (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a with
  | none => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | some =>
    constructor
    · intro h; cases h
    · intro h; cases h.1

theorem arguments_iff {strict args} : arguments strict args = none ↔ Arguments strict args := by
  constructor
  · intro ok
    match args with
    | some [a] => exact .one (argument_iff.mp ok)
    | some [a,b] =>
      have both := neither.mp (show (argument strict a <|> argument strict b) = none from ok)
      exact .two (argument_iff.mp both.1) (argument_iff.mp both.2)
    | none | some [] | some (_ :: _ :: _ :: _) => cases ok
  · intro ok
    cases ok with
    | one a => exact argument_iff.mpr a
    | two a b => exact neither.mpr ⟨argument_iff.mpr a,argument_iff.mpr b⟩

theorem position_iff {use member} : position use member = none ↔ Position use member := by
  constructor
  · cases use <;> cases member <;> intro ok <;> first | constructor | cases ok
  · intro ok; cases ok <;> rfl

theorem violation_iff {strict p} : violation strict p = none ↔ Permitted strict p := by
  unfold violation
  constructor
  · intro ok
    cases kw : p.escaped with
    | true => rw [kw] at ok; cases ok
    | false =>
      cases sel : selected p.selector with
      | false => rw [kw,sel] at ok; cases ok
      | true =>
        rw [kw,sel] at ok
        have both := neither.mp
          (show (arguments strict p.args <|> position p.use p.member) = none from ok)
        exact ⟨kw,selected_iff.mp sel,arguments_iff.mp both.1,position_iff.mp both.2⟩
  · intro ok
    rw [ok.keyword,selected_iff.mpr ok.selector,arguments_iff.mpr ok.arguments,
      position_iff.mpr ok.position]
    rfl

theorem Expression.sloppy {a} (ok : Expression true a) : Expression false a := by
  cases ok with
  | ordinary => exact .ordinary
  | identifier impossible => cases impossible

theorem Permitted.sloppy {p} (ok : Permitted true p) : Permitted false p := by
  refine ⟨ok.keyword,ok.selector,?_,ok.position⟩
  have args := ok.arguments
  generalize p.args = xs at args ⊢
  cases args with
  | one a => exact .one a.sloppy
  | two a b => exact .two a.sloppy b.sloppy

end JsProof.Test262.Negative.Imports
