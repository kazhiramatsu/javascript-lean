import Test262ModuleDeferred
import Test262ModuleAsyncLex

/-!
Module code with a comparison and a private identifier. Both extensions
are disjoint from ordinary words. A line break after a private
sigil cannot be erased by lexing it as two tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleDeferred
open ModuleNamespace
open JsProof.Test262.Runtime (Tokens Input Lexeme)

namespace Lex

def part (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '>',rest => some (.symbol (.word ">"),rest)
  | '#',first :: rest => do
    guard (idStart first)
    let (.symbol (.word identifier),more) ← Runtime.Lex.read false false first rest | none
    return (.symbol (.word ("#" ++ identifier)),more)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,more) ← part line c cs
    let ts ← scan n p.after more
    return p.emit line ts

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} : part line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scanned {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨p,more⟩,step,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨rest,tail,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .next step (ih tail)

theorem Scanned.unique {line cs ts us} (h : Scanned line cs ts) (k : Scanned line cs us) :
    ts = us := by
  induction h generalizing us with
  | done => cases k; rfl
  | next a _ ih =>
    cases k with
    | next b tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans b))
      rw [ih tail]

end Lex

inductive Base where
  | direct | inherited | method
  deriving Repr, DecidableEq

inductive KeyList where
  | all | names | symbols
  deriving Repr, DecidableEq

inductive Probe where
  | prototype | changeProto | extensible | prevent | privateField
  deriving Repr, DecidableEq

inductive Operation where
  | reflect (query : Probe)
  | ownKeys (part : KeyList)
  | read (base : Base) (key : Key)
  | contains (base : Base) (key : Key)
  | descriptor (key : Key)
  | remove (key : Key)
  | assign (key : Key) (value : Values.Text)
  | define (key : Key) (value : Values.Text)
  | field (key : Key) (value : Nat)
  | superSet (key : Key) (value : Nat)
  deriving Repr, DecidableEq

inductive Assertion where
  | equal (n : Nat)
  | greater (n : Nat)
  deriving Repr, DecidableEq

structure Script where
  setup : String
  dependency : String
  initial : Assertion
  operation : Operation
  final : Assertion
  deriving Repr

inductive Declaration where
  | exported (initial : Nat)
  | thenFunction
  deriving Repr

structure Dependency where
  event : Values.Text
  decl : Declaration
  deriving Repr

end JsProof.Test262.ModuleDeferred
