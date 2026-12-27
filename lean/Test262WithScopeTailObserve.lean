import Test262WithScopeTailWrites

/-!
Reevaluate every trailing assertion with the resulting bindings. A
missing lookup has no value. In particular it does not compare equal to
JavaScript undefined. Final reads of the iteration variable are hidden.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
abbrev Lookup := String → Option V

def value (s : World) (rho : Lookup) : Atom → Option V
  | .literal v => some v
  | .name x | .self x => rho x
  | .field x k => do
    let .object i ← rho x | none
    let cells ← s.ordinary i
    return (WithScope.Cells.read cells k).getD .undef

def compare (s : World) (rho : Lookup) (a b : Atom) (test : V → V → Bool) : Bool :=
  ((value s rho a).any fun x => (value s rho b).any fun y => test x y)

def observe (s : World) (rho : Lookup) : Stmt → Bool
  | .seq a b => observe s rho a && observe s rho b
  | .failIf c _ => compare s rho c.left c.right (fun x y => strictEqual x y != c.equal)
  | .same a b => compare s rho a b (fun x y => decide (x = y))
  | _ => false

def Plan.verdict (p : Plan) (ws : Writes) (last : Option V) : Bool :=
  observe p.cursor.state (p.lookup ws last) p.cursor.post

def Plan.check (p : Plan) : Bool :=
  (p.ctx.compile p.keys).any fun ws => coherent ws && p.verdict ws none

def select (p : WithScope.Program) (budget : Nat) : Option Plan := do
  let first ← p.initial
  prepare (← pause budget first)

def check (p : WithScope.Program) : Bool :=
  (select p 1536).any Plan.check
end JsProof.Test262.WithScopeTail
