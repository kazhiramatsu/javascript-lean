import Test262Class

/-!
A class with default constructor, public or private fields, and constant,
generator or private-array methods. The body of an array-valued method
is split into its first private read and subsequent reads.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

inductive Member where
  | field (hidden : Bool) (v : Datum)
  | constant (v : Datum)
  | generator (v : Datum)
  | vector (first : String) (more : List String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Item where
  isStatic : Bool
  name : String
  member : Member
  deriving Repr, DecidableEq, Lean.ToExpr

def Item.lower (item : Item) : Element :=
  ⟨item.isStatic,match item.member with
    | .field hidden v => .field ⟨item.name,hidden,.value (.literal v)⟩
    | .constant v => .method item.name .ordinary { result := .value (.literal v) }
    | .generator v => .generator item.name ⟨[{result := .value (.literal v)}],{}⟩
    | .vector first _ => .method item.name .ordinary {result := .read .self first}⟩

structure Subject where
  className : String
  instanceName : String
  isDeclaration : Bool
  items : List Item
  deriving Repr, DecidableEq, Lean.ToExpr

def Subject.decl (c : Subject) : ClassDecl := ⟨c.className,none,c.items.map Item.lower⟩

def Subject.fieldAt (c : Subject) (static : Bool) (label : String) : Bool :=
  c.items.any fun item =>
    item.isStatic == static && item.name == label &&
      match item.member with
      | .field true _ => true
      | _ => false

/-- Validate all private names in a return array, including the ones
    after the first read. The class checker also enforces unique names. -/
def Subject.checked (c : Subject) : Bool :=
  c.decl.checked && c.items.all fun item =>
    match item.member with
    | .vector first more => (first :: more).all (c.fieldAt item.isStatic)
    | _ => true

inductive Scalar where
  | field (isStatic : Bool) (name : String)
  | call (isStatic : Bool) (name : String)
  | resume (isStatic : Bool) (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Actual where
  | keys (isStatic : Bool)
  | prototypeNames
  | list (values : List Scalar)
  | vector (isStatic : Bool) (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Comparison where
  actual : Actual
  expected : List Datum
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  subject : Subject
  assertions : List Comparison
  deriving Repr, DecidableEq, Lean.ToExpr

def Subject.source (c : Subject) (static : Bool) : String :=
  if static then c.className else c.instanceName

def Subject.public (c : Subject) (static : Bool) (name : String) : Option Member :=
  (c.items.find? fun i =>
    i.isStatic == static && i.name == name && !i.lower.member.hidden).map Item.member

private theorem of_all {xs : List α} {p : α → Bool} {x : α}
    (ok : xs.all p = true) (mem : x ∈ xs) : p x = true := by
  induction mem with
  | head =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ok.1
  | tail _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2

theorem vector_declared {c : Subject} (ok : c.checked = true) {s name first more}
    (member : Item.mk s name (.vector first more) ∈ c.items)
    {label : String} (used : label ∈ first :: more) : c.fieldAt s label = true := by
  have all := (Bool.and_eq_true _ _).mp ok
  have reads := of_all all.2 member
  exact of_all reads used

end JsProof.Test262.Classes.Elements
