import Test262EvalResultTransfer
import Test262CompletionFlowEvaluate

/-!
Control-flow projection and fresh ordinary and boxed object identities. The closed for-loop discards a literal initialization and its false guard skips both update and body. No admitted expression observes the wrapper internals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

inductive Control where
  | blank | block | choose | loop | forLoop | once | switch
  deriving DecidableEq, Lean.ToExpr

def Control.statement : Control → Completions.Flow.Statement
  | .blank => .blank
  | .block => .block []
  | .choose => .choose (.literal (.bool false)) .blank .blank
  | .loop | .forLoop => .loop .none (.literal (.bool false)) .none .blank
  | .once => .once [] .blank
  | .switch => .switchOn (.num 1) []

/-- Both the empty block and the empty statement really do have an
empty result. Other control forms have already filled it with undefined. -/
def Control.raw : Control → Completion
  | .blank | .block => .empty
  | _ => .normal .undef

def Control.annotated : Control → Completions.Completion
  | .blank | .block => Completions.empty
  | _ => Completions.undefined

def Control.events : Control → List Completions.Event
  | .choose => [.choose false]
  | .loop | .forLoop | .once => [.test false]
  | _ => []

theorem flow (p : Control) (s : Completions.State) :
    Completions.Flow.evaluate 1 2 p.statement s =
      some (p.annotated,{s with log := s.log ++ p.events}) := by
  cases p <;> simp only [Control.events,List.append_nil] <;> rfl

def normalValue (c : Completions.Completion) : Completion :=
  match c.value with
  | none => .empty
  | some x => .normal (.primitive x.datum)

theorem projected (p : Control) :
    normalValue p.annotated = p.raw ∧ p.annotated.kind = .normal ∧
    transfer p.raw = .normal .undef := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

inductive Slot where
  | varX | varY
  deriving DecidableEq, Lean.ToExpr

def Slot.spelling : Slot → String
  | .varX => "x"
  | .varY => "y"

inductive Code where
  | flow (p : Control)
  | declare (v : Nat)
  | lookup (x : Slot)
  | store (x : Slot) (value : Nat)
  | copy (x y : Slot)
  | increment (x : Slot)
  | literal (n : Nat)
  | quoted (s : Text)
  | raise (n : Nat)
  deriving DecidableEq, Lean.ToExpr

inductive Allocation where
  | ordinary
  | numeric (n : Nat)
  | boolean (b : Bool)
  | string (s : Text)
  deriving DecidableEq, Lean.ToExpr

structure State where
  global : Object := {}
  objects : List Allocation := []

def State.make (s : State) (object : Allocation) : V × State :=
  (.object s.objects.length,{s with objects := s.objects ++ [object]})

theorem fresh (s : State) (a b : Allocation) :
    (s.make a).1 ≠ ((s.make a).2.make b).1 := by
  simp only [State.make,List.length_append,List.length_cons,List.length_nil]
  intro h
  have eq := Objects.Value.object.inj h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) eq

def Slot.key (x : Slot) := GeneratorMeta.key x.spelling

def State.read (s : State) (x : Slot) : Option V := do
  let some (.data value _ _ _) := s.global.own x.key | none
  pure value

def State.declare (s : State) (x : Slot) (deletable : Bool) : Option State := do
  let g ← LexicalDynamic.declare s.global x.key deletable
  pure {s with global := g}

def State.assign (s : State) (x : Slot) (v : V) : Option State := do
  let _ ← s.read x
  let g ← LexicalDynamic.put s.global x.key v
  pure {s with global := g}

theorem assign_exact {s : State} {x : Slot} {v e c}
    (had : s.global.own x.key = some (.data v true e c)) (out : V) :
    ∃ t, s.assign x out = some t ∧ t.global.own x.key = some (.data out true e c) ∧
      t.objects = s.objects ∧ ∀ q, q ≠ x.key → t.global.own q = s.global.own q := by
  obtain ⟨g,step,read,rest⟩ := LexicalDynamic.assign_preserves had out
  have ok : s.read x = some v := by rw [State.read,had]; rfl
  exact ⟨_,repack ok (repack step rfl),read,rfl,rest⟩

end JsProof.Test262.EvalResult
