import ObjectForInExact
import Test262LabelBreakStep

/-!
Edition 16 B.3.5, non-strict only. In a fresh ordinary IIFE the binding identifier a denotes its local mutable var cell. Resolve it before the side-effecting initializer, assign that value to the cell and only then evaluate the optional assignment in the comma expression on the right. The fresh literal has no enumerable inherited keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexForIn
open Objects (Heap)
open Values (Text Number)
open GeneratorMeta (key num)

abbrev V := Objects.Value

inductive Seed where
  | zero | preIncrement | sequence
  deriving Lean.ToExpr

structure Locals where
  current : V := .undef
  stored : V := .undef
  effects : Nat := 0
  iterations : Nat := 0

structure Form where
  seed : Seed
  capture : Bool
  nonempty : Bool
  countBody : Bool
  deriving Lean.ToExpr

def negative (n : Nat) : V := .primitive (.number (Number.ofNat n).negate)

def evaluate (i : Seed) (s : Locals) : V × Locals :=
  match i with
  | .zero => (num 0,s)
  | .preIncrement => (num (s.effects+1),{s with effects := s.effects+1})
  | .sequence => (negative 1,{s with effects := s.effects+1})

def put (s : Locals) (v : V) : Locals := {s with current := v}

def object (nonempty : Bool) : Objects.Object :=
  let entries := if nonempty then
    [(key "a",Objects.Descriptor.fresh (num 0)),(key "b",.fresh (num 1)),
      (key "c",.fresh (num 2))] else []
  {prototype := some 1, properties := entries}

def rhs (p : Form) (s : Locals) : Heap Locals :=
  let t := if p.capture then {s with stored := s.current} else s
  ⟨[object p.nonempty,{}],t⟩

def prepare (p : Form) : Heap Locals :=
  let (v,s) := evaluate p.seed {}
  rhs p (put s v)

inductive Head (p : Form) : Heap Locals → Prop where
  | done {value s t} (initial : evaluate p.seed {} = (value,s))
      (assigned : put s value = t) : Head p (rhs p t)

theorem prepare_iff {p h} : prepare p = h ↔ Head p h := by
  constructor
  · intro same
    cases same
    exact .done (value := (evaluate p.seed {}).1) (s := (evaluate p.seed {}).2) rfl rfl
  · rintro ⟨ok,rfl⟩
    rw [prepare,ok]

def seeded : Seed → V
  | .zero => num 0
  | .preIncrement => num 1
  | .sequence => negative 1

def writes : Seed → Nat
  | .zero => 0
  | .preIncrement | .sequence => 1

theorem prepared (p : Form) :
    (prepare p).extra.current = seeded p.seed ∧
    (prepare p).extra.stored = (if p.capture then seeded p.seed else .undef) ∧
    (prepare p).extra.effects = writes p.seed ∧ (prepare p).extra.iterations = 0 := by
  obtain ⟨i,c,shape,count⟩ := p
  cases i <;> cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem increment_exact {i : Nat} (ok : i+1 ≤ 2^53) :
    (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
    (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074) := by
  obtain ⟨x,_,z⟩ := LabelBreak.add_units ok
  rw [Nat.one_mul] at z
  exact ⟨x,z⟩

end JsProof.Test262.AnnexForIn
