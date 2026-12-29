import Test262ScalarConstructorWitness
import Test262BufferSlotsRead

/-!
Preserve keys and trial value through the parser. A strict delete statement uses a different harness profile and only certifies the strict Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarConstructor
open JsProof.Values JsProof.Objects
open PrototypeGlobals (key parent root global ctor functionPrototype objectPrototype)
open IntrinsicOwn (Reads Present)
open PrototypeGuards (Fixed Refuses)
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish ascii)

abbrev lex := BufferSlots.lex

inductive Mode where
  | bare | helper | strictHelper
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.allows (m : Mode) (strict : Bool) := decide (m ≠ .strictHelper) || strict

inductive Program where
  | absent (field : Text)
  | enumeration (loop field : Text)
  | attempt (check : Text) (value : Nat)
  | remove (check : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def probe (ts : Tokens) : Option Program := do
  let ⟨.str k,_⟩ :: ts ← take [.word "assert",.lp,.bang,.word "BigInt",.dot,
    .word "hasOwnProperty",.lp] ts | none
  let ts ← take [.rp] ts
  let [] ← finish ts | none
  pure (.absent k)

def enumeration (ts : Tokens) : Option Program := do
  let ⟨.str loop,_⟩ :: ts ← take [.word "for",.lp,.word "x",.word "in",.word "Boolean",
    .rp,.lc,.word "assert",.dot,.word "notSameValue",.lp,.word "x",.comma] ts | none
  let ts ← finish ts
  let ⟨.str k,_⟩ :: ts ← take [.rc,.word "assert",.lp,.bang,.word "Boolean",.dot,
    .word "propertyIsEnumerable",.lp] ts | none
  let ts ← take [.rp] ts
  let [] ← finish ts | none
  pure (.enumeration loop k)

def attempt (ts : Tokens) : Option Program := do
  let ⟨.str k,_⟩ :: ts ← take [.word "var",.word "x",.eq,.word "Boolean",.dot,
    .word "prototype",.semi,.word "verifyNotWritable",.lp,.word "Boolean",.comma] ts | none
  let ⟨.number n,_⟩ :: ts ← take [.comma,.word "null",.comma] ts | none
  let ts ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "Boolean",.dot,.word "prototype",.comma,.word "x"] ts
  let [] ← finish ts | none
  pure (.attempt k n)

def remove (ts : Tokens) : Option Program := do
  let ⟨.str k,_⟩ :: ts ← take [.word "verifyNotConfigurable",.lp,.word "Boolean",.comma] ts | none
  let ⟨.arrow,false⟩ :: ts ← take [.rp,.semi,.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] ts | none
  let ts ← take [.lc,.word "delete",.word "Boolean",.dot,.word "prototype",.semi,.rc] ts
  let [] ← finish ts | none
  pure (.remove k)

def parse (ts : Tokens) : Option Program :=
  probe ts <|> enumeration ts <|> attempt ts <|> remove ts

def approved : Mode → Program → Bool
  | .bare,.absent k => decide (k = ascii "parseInt")
  | .bare,.enumeration a b => decide (a = ascii "prototype" ∧ b = a)
  | .helper,.attempt k n => decide (k = ascii "prototype" ∧ n = 1)
  | .strictHelper,.remove k => decide (k = ascii "prototype")
  | _,_ => false

inductive Runs : Mode → Program → Prop where
  | absent : Missing → Runs .bare (.absent (ascii "parseInt"))
  | hidden : Hidden → Runs .bare (.enumeration (ascii "prototype") (ascii "prototype"))
  | write : WriteEffect t j → Runs .helper (.attempt (ascii "prototype") 1)
  | delete : DeleteEffect t j → Runs .strictHelper (.remove (ascii "prototype"))

theorem approved_iff : approved m p = true ↔ Runs m p := by
  constructor
  · intro ok
    cases m <;> cases p <;> try contradiction
    · rw [approved,decide_eq_true_eq] at ok
      cases ok
      exact .absent missing
    · rw [approved,decide_eq_true_eq] at ok
      rcases ok with ⟨rfl,rfl⟩
      exact .hidden hidden
    · rw [approved,decide_eq_true_eq] at ok
      rcases ok with ⟨rfl,rfl⟩
      obtain ⟨_,_,h⟩ := write
      exact .write h
    · rw [approved,decide_eq_true_eq] at ok
      cases ok
      obtain ⟨_,_,h⟩ := deletion
      exact .delete h
  · intro run
    cases run <;> rfl

end JsProof.Test262.ScalarConstructor
