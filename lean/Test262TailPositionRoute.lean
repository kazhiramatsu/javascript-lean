import Test262TailPositionTerm
import ObjectToDescriptor

/-!
The restricted statement grammar admits at most one wrapper. The projected execution path records all possible scope changes and the statement tests before a tail transfer. None denotes a missed site or an unsupported continuation, never a JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

theorem atom_truth (a : Atom) :
    Objects.Properties.truthy a.value = a.truth ∧
    (a.value = .undef ∨ a.value = .primitive .null ↔ a.nullish = true) := by
  cases a with
  | null => exact ⟨rfl,fun _ => rfl,fun _ => .inr rfl⟩
  | undef => exact ⟨rfl,fun _ => rfl,fun _ => .inl rfl⟩
  | zero | flag _ =>
    refine ⟨rfl,?_,fun h => by cases h⟩
    intro h
    cases h with | inl e | inr e => cases e

inductive Local where
  | empty
  | variable (init : Bool)
  | constant
  | iteration
  | caught
  deriving Repr, Lean.ToExpr

def Local.names : Local → FunctionReturn.Env
  | .empty => []
  | .variable false => [("x",.undef)]
  | .variable true | .constant | .iteration => [("x",num 0)]
  | .caught => [("err",.primitive .null)]

def extend (s : Local) (c : Context) : Context :=
  let frame := c.bindings
  {c with bindings := {frame with localNames := s.names ++ frame.localNames}}

theorem untouched (s : Local) (c : Context) :
    (extend s c).bindings.get "n" = c.bindings.get "n" ∧
    (extend s c).bindings.get "f" = c.bindings.get "f" ∧
    (extend s c).bindings.get "callCount" = c.bindings.get "callCount" ∧
    (extend s c).bindings.get "undefined" = c.bindings.get "undefined" ∧
    (extend s c).bindings.strict = c.bindings.strict ∧
    (extend s c).world = c.world ∧ (extend s c).stack = c.stack := by
  cases s with
  | «variable» b => cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | empty | constant | iteration | caught => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Binding where
  | constant | lexical | variable | existing
  deriving Repr, Lean.ToExpr

inductive Protected where
  | caught (throwing hasFinally : Bool)
  | finalizer (hasCatch : Bool)
  deriving Repr, Lean.ToExpr

inductive Region where
  | direct
  | block (voidFirst : Bool)
  | loop (bodyFirst test : Bool)
  | indexed (binding : Binding)
  | branch (test onTrue : Bool)
  | label
  | cases (same : Bool) (emptyDefault : Bool)
  | otherwise
  | attempt (part : Protected)
  deriving Repr, Lean.ToExpr

def Region.entry : Region → Local
  | .indexed .variable | .indexed .existing => .variable false
  | _ => .empty

/-- With a finally clause the catch block is not a tail position. -/
def Region.tail : Region → Bool
  | .attempt (.caught _ true) => false
  | _ => true

inductive Event where
  | voided | test (value : Bool) | init (binding : Binding) | clone | label
  | matchCase | fallback | throwNull | catchNull | skipCatch | finalize
  deriving Repr, Lean.ToExpr

structure Path where
  events : List Event
  scope : Local

/-- Effects before the unique return site. A return from the first
iteration bypasses the increment, all back edges and a do-while test. -/
def Region.enter : Region → Option Path
  | .direct | .block false => some ⟨[],.empty⟩
  | .block true => some ⟨[.voided],.empty⟩
  | .loop true _ => some ⟨[],.empty⟩
  | .loop false b => if b then some ⟨[.test true],.empty⟩ else none
  | .indexed .constant => some ⟨[.init .constant],.constant⟩
  | .indexed .lexical => some ⟨[.init .lexical,.clone],.iteration⟩
  | .indexed .variable => some ⟨[.init .variable],.variable true⟩
  | .indexed .existing =>
    if (Values.Number.ofNat 1).gt (Values.Number.ofNat 0) then some ⟨[.init .existing,.test true],.variable true⟩ else none
  | .branch test onTrue => if test = onTrue then some ⟨[.test test],.empty⟩ else none
  | .label => some ⟨[.label],.empty⟩
  | .cases found _ => if found then some ⟨[.matchCase],.empty⟩ else none
  | .otherwise => some ⟨[.fallback],.empty⟩
  | .attempt (.caught true _) => some ⟨[.throwNull,.catchNull],.caught⟩
  | .attempt (.caught false _) => none
  | .attempt (.finalizer true) => some ⟨[.skipCatch,.finalize],.empty⟩
  | .attempt (.finalizer false) => some ⟨[.finalize],.empty⟩

structure Program where
  region : Region
  operand : Term
  deriving Repr, Lean.ToExpr

def locate (strict : Bool) (p : Program) : Option Path :=
  if strict && p.region.tail && p.operand.tail then
    match p.operand.eval with
    | .transfer => p.region.enter
    | _ => none
  else none

structure Reached (strict : Bool) (p : Program) (route : Path) : Prop where
  enabled : strict = true
  syntactic : p.region.tail = true
  reached : p.region.enter = some route
  selected : Selected p.operand

theorem locate_iff : locate strict p = some r ↔ Reached strict p r := by
  constructor
  · unfold locate
    split
    next flag =>
      rw [Bool.and_eq_true,Bool.and_eq_true] at flag
      cases seen : p.operand.eval with
      | value _ | pending => intro bad; cases bad
      | transfer => exact fun ok => ⟨flag.1.1,flag.1.2,ok,selected_iff.mp seen⟩
    next => intro bad; cases bad
  · intro ok
    rw [locate,ok.enabled,ok.syntactic,ok.selected.tail,ok.selected.eval]
    exact ok.reached

theorem caught_effects (e : Term) :
    locate true ⟨.attempt (.caught true true),e⟩ = none ∧
    locate true ⟨.attempt (.caught false false),e⟩ = none := by
  refine ⟨rfl,?_⟩
  cases h : locate true ⟨.attempt (.caught false false),e⟩ with
  | none => rfl
  | some r => cases (locate_iff.mp h).reached

end JsProof.Test262.TailPosition
