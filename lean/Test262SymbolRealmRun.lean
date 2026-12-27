import Test262SymbolHome

/-! Both sides resolve the actual member. Equality never depends on
an assumption that the two property names in a test coincide. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolRealm
open Objects Symbols
open PrimitiveHome (key address)
open BigIntMethod (Origin)

inductive Member where
  | ctor
  | method (key : Method)
  | constant (name : Constant)
  deriving Repr, Lean.ToExpr

def Member.value (r : Origin) : Member → Objects.Value
  | .ctor => .object (address r .symbol)
  | .method m => .object (m.id r)
  | .constant c => .symbol c.id

def Member.Resolved (r : Origin) : Member → Prop
  | .ctor => Properties.intrinsicArity "Symbol" = some 0
  | .method m =>
    Properties.Method.mk ["Symbol"] m.name m.name 1 ∈ Properties.standard "Symbol" ∧
    world.node (m.id r) = some (body r) ∧
    ∀ call : Calls Unit, Get call world (address r .symbol) (key m.name) (.object (address r .symbol))
      1 (.normal (.object (m.id r)),world)
  | .constant c =>
    IntrinsicType.wellKnown c.name = true ∧
    ∀ call : Calls Unit, Get call world (address r .symbol) (key c.name) (.object (address r .symbol))
      1 (.normal (.symbol c.id),world)

theorem resolved (r : Origin) (x : Member) : x.Resolved r := by
  cases x with
  | ctor => rfl
  | method m => exact ⟨method_registered m,allocated r m,read_method r m⟩
  | constant c => exact ⟨(registered c).1,read_constant r c⟩

theorem same_constant (a b : Constant) :
    Properties.same (Member.value .current (.constant a))
      (Member.value .foreign (.constant b)) = true ↔ a = b := by
  rw [Member.value,Member.value,Properties.same,decide_eq_true_eq,constant_identity]

theorem methods_differ (a b : Method) :
    Properties.same (Member.value .current (.method a))
      (Member.value .foreign (.method b)) = false :=
  decide_eq_false (separate a b)

theorem constructors_differ :
    Properties.same (Member.value .current .ctor) (Member.value .foreign .ctor) = false :=
  decide_eq_false (PrimitiveHome.distinct .symbol .symbol)

structure Statement where
  left : Member
  right : Member
  equal : Bool
  deriving Repr, Lean.ToExpr

def Statement.check (s : Statement) :=
  decide (Properties.same (s.left.value .current) (s.right.value .foreign) = s.equal)

def Statement.Holds (s : Statement) :=
  s.left.Resolved .current ∧ s.right.Resolved .foreign ∧
  (s.left.value .current = s.right.value .foreign ↔ s.equal = true)

theorem holds (s : Statement) (ok : s.check = true) : s.Holds := by
  rw [Statement.check,decide_eq_true_eq] at ok
  refine ⟨resolved _ _,resolved _ _,?_⟩
  rw [← Properties.same_iff,ok]

abbrev Program := List Statement
def check (p : Program) := p.all Statement.check

structure Verified (p : Program) : Prop where
  separate : address .current .symbol ≠ address .foreign .symbol
  lookup : ∀ r, ∀ call : Calls Unit, Get call world (address r .global) (key "Symbol")
    (.object (address r .global)) 1 (.normal (.object (address r .symbol)),world)
  assertions : BigIntMethod.Visits Statement.Holds p

theorem verified {p : Program} (ok : check p = true) : Verified p :=
  ⟨PrimitiveHome.distinct _ _,binding,BigIntMethod.all holds ok⟩

end JsProof.Test262.SymbolRealm
