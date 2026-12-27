import Test262ClassEvalSyntax

/-!
ECMA-262 (2025), 8.5.1, 9.4.3, 15.7.9–10 and 19.2.1.1.
GetThisEnvironment skips lexical arrow bindings. A field initializer
has a method's home object and its own function environment. It is not
a derived constructor, even when the surrounding class has a parent.
Indirect eval always starts with the global context.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

structure Context where
  inFunction : Bool
  inMethod : Bool
  derivedConstructor : Bool
  inField : Bool
  deriving Repr, DecidableEq

def global : Context := ⟨false,false,false,false⟩
def initializer : Context := ⟨true,true,false,true⟩

inductive Scope where
  | binding (ctx : Context)
  | lexical (outer : Scope)
  deriving Repr

def Scope.surround (ctx : Context) : Nat → Scope
  | 0 => .binding ctx
  | n+1 => .lexical (surround ctx n)

def Scope.thisContext : Scope → Context
  | .binding ctx => ctx
  | .lexical outer => outer.thisContext

theorem Scope.lexical_this (ctx : Context) (n : Nat) :
    (surround ctx n).thisContext = ctx := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def Payload.context (p : Payload) : Context :=
  if p.direct then (Scope.surround initializer p.position.depth).thisContext else global

theorem direct {p : Payload} (ok : p.direct = true) : p.context = initializer := by
  rw [Payload.context,ok]
  exact Scope.lexical_this _ _

theorem indirect {p : Payload} (ok : p.direct = false) : p.context = global := by
  rw [Payload.context,ok]
  rfl

inductive Feature where
  | newTarget | superProperty | superCall | arguments
  deriving Repr, DecidableEq

def Leaf.feature : Leaf → Feature
  | .arguments => .arguments
  | .newTarget => .newTarget
  | .superProperty _ => .superProperty
  | .superCall _ => .superCall

-- An arrow is transparent to all four tests. The optional flag write
-- contains no relevant occurrence. A property on super() still contains
-- a SuperCall, not a SuperProperty.
inductive Contains : Term → Feature → Prop
  | immediate : Contains (.immediate leaf) leaf.feature
  | arrow : Contains (.arrow leaf) leaf.feature

theorem contains_iff (t : Term) (k : Feature) : Contains t k ↔ t.leaf.feature = k := by
  constructor
  · intro ok
    cases ok <;> rfl
  · intro ok
    cases ok
    cases t with
    | immediate _ => exact .immediate
    | arrow _ => exact .arrow

def Context.blocks (ctx : Context) : Feature → Bool
  | .newTarget => !ctx.inFunction
  | .superProperty => !ctx.inMethod
  | .superCall => !ctx.derivedConstructor
  | .arguments => ctx.inField

def Violation (ctx : Context) (body : Code) (reason : Feature) : Prop :=
  Contains body.term reason ∧ ctx.blocks reason = true

def checkSyntax (ctx : Context) (body : Code) : Option Feature :=
  let symbol := body.term.leaf.feature
  if ctx.blocks symbol then some symbol else none

theorem syntax_iff (ctx : Context) (body : Code) (reason : Feature) :
    checkSyntax ctx body = some reason ↔ Violation ctx body reason := by
  rw [Violation,contains_iff]
  unfold checkSyntax
  dsimp only
  split
  · rename_i yes
    constructor
    · intro h
      cases h
      exact ⟨rfl,yes⟩
    · rintro ⟨rfl,_⟩
      rfl
  · rename_i no
    constructor
    · intro h
      cases h
    · rintro ⟨rfl,yes⟩
      exact False.elim (no yes)

theorem clean_iff (ctx : Context) (body : Code) :
    checkSyntax ctx body = none ↔ ∀ reason, ¬ Violation ctx body reason := by
  constructor
  · intro clean reason bad
    have contradiction := (syntax_iff ctx body reason).mpr bad
    rw [clean] at contradiction
    cases contradiction
  · intro clean
    cases found : checkSyntax ctx body with
    | none => rfl
    | some r => exact False.elim (clean r ((syntax_iff _ _ _).mp found))

theorem direct_violations (body : Code) (reason : Feature) :
    Violation initializer body reason ↔
      Contains body.term reason ∧ (reason = .arguments ∨ reason = .superCall) := by
  rw [Violation]
  exact and_congr_right fun _ => by
    cases reason with
    | arguments => exact iff_of_true rfl (.inl rfl)
    | superCall => exact iff_of_true rfl (.inr rfl)
    | _ => exact iff_of_false (by intro h; cases h) (by rintro (h|h) <;> cases h)

theorem indirect_violations (body : Code) (reason : Feature) :
    Violation global body reason ↔
      Contains body.term reason ∧ reason ≠ .arguments := by
  rw [Violation]
  exact and_congr_right fun _ => by
    cases reason with
    | arguments => exact iff_of_false (by intro h; cases h) (fun h => h rfl)
    | _ => exact iff_of_true rfl (by intro h; cases h)

theorem super_never (p : Payload) (seen : Contains p.code.term .superCall) :
    checkSyntax p.context p.code = some .superCall := by
  apply (syntax_iff _ _ _).mpr
  cases h : p.direct with
  | true => rw [direct h]; exact ⟨seen,rfl⟩
  | false => rw [indirect h]; exact ⟨seen,rfl⟩
end JsProof.Test262.Classes.FieldEval
