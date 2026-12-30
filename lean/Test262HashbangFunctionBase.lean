import Test262TemplateValuesLex
import ObjectDynamicFunction
import TestNegativeLexicalGrammar

/-!
ECMA-262 2025 §20.2.1.1.1 steps 7–20. Only Script and Module have the initial hashbang lexical goal. A dynamic parameter list and an LF-wrapped body do not. A denied host policy is never mistaken for a syntax error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HashbangFunction
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open GeneratorMeta (ascii key str fn hidden)
open JsProof.Objects
open JsProof.Objects.Assign (bind_some_iff)
open JsProof.Objects.DynamicFunction (Action Source Prepared prepare_iff)

inductive Kind where
  | ordinary | asyncFn | generator | asyncGenerator
  deriving Repr, Lean.ToExpr

def Kind.name : Kind → String
  | .ordinary => "Function"
  | .asyncFn => "AsyncFunction"
  | .generator => "GeneratorFunction"
  | .asyncGenerator => "AsyncGeneratorFunction"

def kinds : List Kind := [.ordinary,.asyncFn,.generator,.asyncGenerator]

inductive Mode where
  | call | construct
  deriving Repr, Lean.ToExpr

inductive Slot where
  | params | body
  deriving Repr, Lean.ToExpr

inductive Goal where
  | script | moduleCode | part (kind : Kind) (slot : Slot)

/-- The two ways a leading hash may begin a token. For a private name
a literal next character must start an identifier, or a backslash must
introduce an escape. These necessary conditions suffice to reject '!'. -/
inductive Lead : Goal → Nat → Nat → Prop
  | script : Lead .script 0 33
  | moduleCode : Lead .moduleCode 0 33
  | privateName : Negative.LexicalErrors.IdentifierCode .first next → Lead goal offset next
  | privateEscape : Lead goal offset 92

theorem forbidden (kind : Kind) (slot : Slot) (offset : Nat) :
    ¬ Lead (.part kind slot) offset 33 := by
  intro h
  cases h with
  | privateName ok => cases ok.ascii (by decide)

def Slot.offset : Slot → Nat
  | .params => 0
  | .body => 1

def Slot.args : Slot → Text → List Text
  | .params,s => [s,[]]
  | .body,s => [s]

def Slot.source : Slot → Text → Source
  | .params,s => ⟨s,[]⟩
  | .body,s => ⟨[],s⟩

def Slot.parsed : Slot → Source → Text
  | .params,p => p.parameters
  | .body,p => 10 :: p.body ++ [10]

def literal : Action Unit Unit Text Text := fun _ s => some (.ok s,())

theorem converted (slot : Slot) (text : Text) :
    Prepared literal literal () (slot.args text) (.ok (slot.source text),()) := by
  apply prepare_iff.mp
  cases slot with
  | body => rfl
  | params =>
    change some (Objects.DynamicFunction.Flow.ok (E := Unit)
      (Source.mk (text ++ []) []),()) = _
    rw [List.append_nil];rfl

inductive Failure where
  | blocked | syntax (slot : Slot)
  deriving Repr, Lean.ToExpr

/-- Check the parameter text first. Only empty parameters admit the
body check. Arbitrary syntax outside the proven bad prefix is unknown. -/
def compile (strings : Bool) (p : Source) : Option Failure :=
  if !strings then some .blocked else
  match p.parameters with
  | 35::33::_ => some (.syntax .params)
  | [] => match Slot.body.parsed p with
      | 10::35::33::_ => some (.syntax .body)
      | _ => none
  | _ => none

theorem blocked (p : Source) : compile false p = some .blocked := rfl

def malformed : Text → Bool
  | 35::33::_ => true
  | _ => false

theorem bad_iff (s : Text) : malformed s = true ↔ ∃ rest, s = 35::33::rest := by
  constructor
  · intro ok
    unfold malformed at ok
    split at ok
    next rest => exact ⟨rest,rfl⟩
    next => cases ok
  · rintro ⟨_,rfl⟩;rfl


structure Failed (kind : Kind) (slot : Slot) (text : Text) : Prop where
  ordered : Prepared literal literal () (slot.args text) (.ok (slot.source text),())
  stage : compile true (slot.source text) = some (.syntax slot)
  grammar : ¬ Lead (.part kind slot) slot.offset 33
  position : ∃ rest, slot.parsed (slot.source text) =
    (if slot matches .body then [10] else []) ++ (35 :: 33 :: rest)

theorem failed (kind : Kind) (slot : Slot) (ok : malformed text = true) :
    Failed kind slot text := by
  obtain ⟨rest,rfl⟩ := (bad_iff _).mp ok
  refine ⟨converted ..,?_,forbidden kind slot slot.offset,?_⟩
  · cases slot <;> rfl
  · cases slot with
    | params => exact ⟨rest,rfl⟩
    | body => exact ⟨rest ++ [10],rfl⟩

end JsProof.Test262.HashbangFunction
