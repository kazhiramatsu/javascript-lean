import TestNegativeBindingRead

/-!
Necessary conditions for destructuring assignments, loop heads and
declaration lists. ECMA-262 (2025) §§13.15.5, 14.3, 14.7.4–5, 14.15 and
Annex B.3.5, with the resource declaration restrictions from the current
ForDeclaration grammar. Bare calls retain the legacy sloppy exception.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.IterationErrors

inductive Operator where
  | keys | values | asyncValues
  deriving Repr

inductive Declaration where
  | variableDecl | lexical | resource
  deriving Repr

inductive Shape where
  | identifier | member | pattern | method | thisValue | comma | optional | call | assignment
  deriving Repr

inductive Assignable : Bool → Shape → Prop where
  | id : Assignable strict .identifier
  | member : Assignable strict .member
  | pattern : Assignable strict .pattern
  | legacy : Assignable false .call

def assignable : Bool → Shape → Bool
  | _, .identifier | _, .member | _, .pattern | false, .call => true
  | _, _ => false

theorem assignable_iff {strict shape} : assignable strict shape = true ↔ Assignable strict shape := by
  constructor
  · intro yes
    cases strict <;> cases shape <;> first | constructor | cases yes
  · intro ok; cases ok <;> rfl

/-- The Annex B initializer exception is confined to a single identifier
    in a non-strict for-in var head. Every supported for-of declaration
    consists of one uninitialized binding. -/
inductive Head : Bool → Operator → Declaration → Bindings.Target → Bool → Bool → Prop where
  | varHead : Head strict op .variableDecl target false false
  | lexical : Head strict op .lexical target false false
  | resource : Head strict .values .resource .identifier false false
  | asyncResource : Head strict .asyncValues .resource .identifier false false
  | legacy : Head false .keys .variableDecl .identifier true false

def headOk : Bool → Operator → Declaration → Bindings.Target → Bool → Bool → Bool
  | _, _, .variableDecl, _, false, false | _, _, .lexical, _, false, false => true
  | _, .values, .resource, .identifier, false, false
  | _, .asyncValues, .resource, .identifier, false, false => true
  | false, .keys, .variableDecl, .identifier, true, false => true
  | _, _, _, _, _, _ => false

theorem Head.checked {strict op d t init multi} (h : Head strict op d t init multi) :
    headOk strict op d t init multi = true := by
  cases h <;> rfl

theorem Head.sloppy {op d t init multi} (h : Head true op d t init multi) :
    Head false op d t init multi := by
  cases h <;> constructor

theorem Head.initializer {strict op d t multi} (h : Head strict op d t true multi) :
    strict = false ∧ op = .keys ∧ d = .variableDecl ∧ t = .identifier ∧ multi = false := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Head.single {strict op d t init multi} (h : Head strict op d t init multi) :
    multi = false := by cases h <;> rfl

def leftOk (op : Operator) (w : Names.Spelled) : Bool :=
  match op with
  | .keys => true
  | .values => !w.raw "let" && !w.raw "async"
  | .asyncValues => !w.raw "let"

inductive Observation where
  | rule (q : Bindings.Observation)
  | target (shape : Shape)
  | head (op : Operator) (decl : Declaration) (target : Bindings.Target)
      (initialized multiple : Bool)
  | distinct (bound : List String)
  | absent (name : String) (bound : List String)
  | bareLeft (op : Operator) (w : Names.Spelled)
  | separator (w : Names.Spelled) (expected : String)
  | commaOnRight (op : Operator)
  | statementLet (arrayHead : Bool)
  | afterShorthand (next : Char)
  deriving Repr

abbrev Facts := List Observation

inductive Allowed (strict : Bool) : Observation → Prop where
  | rule : Bindings.Allowed strict q → Allowed strict (.rule q)
  | target : Assignable strict shape → Allowed strict (.target shape)
  | head : Head strict op d t init multi → Allowed strict (.head op d t init multi)
  | distinct : xs.Nodup → Allowed strict (.distinct xs)
  | absent : name ∉ xs → Allowed strict (.absent name xs)
  | bareLeft : leftOk op w = true → Allowed strict (.bareLeft op w)
  | separator : w.raw keyword = true → Allowed strict (.separator w keyword)
  | commaOnRight : Allowed strict (.commaOnRight .keys)
  | statementLet : Allowed strict (.statementLet false)
  | afterShorthand : c = ',' ∨ c = '}' → Allowed strict (.afterShorthand c)

def allowed (strict : Bool) : Observation → Bool
  | .rule q => Bindings.allowed strict q
  | .target shape => assignable strict shape
  | .head op decl target initialized multiple => headOk strict op decl target initialized multiple
  | .distinct xs => Bindings.distinct xs
  | .absent name xs => Bindings.fresh name xs
  | .bareLeft op w => leftOk op w
  | .separator w keyword => w.raw keyword
  | .commaOnRight .keys | .statementLet false => true
  | .commaOnRight _ | .statementLet true => false
  | .afterShorthand c => decide (c = ',' ∨ c = '}')

theorem Allowed.checked {strict q} (h : Allowed strict q) : allowed strict q = true := by
  cases h with
  | rule ok => exact ok.checked
  | target ok => exact assignable_iff.mpr ok
  | head ok => exact ok.checked
  | distinct ok => exact Bindings.distinct_iff.mpr ok
  | absent ok => exact Bindings.fresh_iff.mpr ok
  | bareLeft ok | separator ok => exact ok
  | afterShorthand ok => exact decide_eq_true ok
  | _ => rfl

theorem Allowed.sloppy {q} (h : Allowed true q) : Allowed false q := by
  cases h with
  | rule ok => exact .rule ok.sloppy
  | target ok => cases ok <;> exact .target (by constructor)
  | head ok => exact .head ok.sloppy
  | distinct ok => exact .distinct ok
  | absent ok => exact .absent ok
  | bareLeft ok => exact .bareLeft ok
  | separator ok => exact .separator ok
  | commaOnRight => exact .commaOnRight
  | statementLet => exact .statementLet
  | afterShorthand ok => exact .afterShorthand ok

end JsProof.Test262.Negative.IterationErrors
