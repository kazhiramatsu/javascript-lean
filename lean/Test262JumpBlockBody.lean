import Test262JumpBlockLoop

/-!
The inner do occurs before the outer y increment. A matching inner break reaches that increment and the block function declaration. An outer break bypasses both. The IIFE catches only a return and consumes its own ordinary fallthrough.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open JumpGroup (Atom)
open GeneratorMeta (unpack repack)

structure Nested where
  returnsAt : Nat
  localBreak : Bool
  deriving Lean.ToExpr

inductive Form where
  | global (value skipped : Nat)
  | called (returnsAt : Nat) (nested : Option Nested)
  deriving Lean.ToExpr

def Form.home : Form → Home
  | .global .. => .script
  | .called .. => .procedure

def Form.nested : Form → Bool
  | .called _ (some _) => true
  | _ => false

def outerName := "LABEL_DO_LOOP"
def innerName := "LABEL_NESTED_LOOP"

def inner (p : Nested) :=
  let target := if p.localBreak then innerName else outerName
  doZero innerName (follow (label "LABEL_IN_NESTED" (increase .xx))
    (follow (maybeReturn .xx p.returnsAt)
      (follow (jump (some target)) (label "LABEL_IN_NESTED_2" (increase .yy)))))

def prelude : Form → Act
  | .global n dead =>
    follow (label "LABEL_IN" (set .x n false))
      (follow (jump none) (label "LABEL_IN_2" (set .y dead true)))
  | .called atX child =>
    let middle := match child with
      | none => jump (some outerName)
      | some p => inner p
    follow (label "LABEL_IN" (increase .x)) (follow (maybeReturn .x atX)
      (follow middle (label "LABEL_IN_2" (increase .y))))

def primary (p : Form) := doZero outerName (around (follow (prelude p) declaration))

def another : Act :=
  doZero "LABEL_ANOTHER_LOOP" (fun t => some (.normal none,{t with another := true}))

def main (p : Form) := follow (primary p) (follow another TryFlow.empty)

def call (a : Act) : Act := fun s => do
  let (exit,t) ← a s
  match exit with
  | .normal _ => pure (.normal (some .undef),t)
  | .returned v => pure (.normal (some v),{t with returned := true})
  | _ => none

def scriptBody (p : Form) : Act :=
  match p.home with
  | .script => main p
  | .procedure => call (main p)

def execute (mode : Bool) (p : Form) :=
  scriptBody p (initial p.home mode p.nested)

theorem call_iff {a s out} :
    call a s = some out ↔
    (∃ slot t, a s = some (.normal slot,t) ∧ out = (.normal (some .undef),t)) ∨
    (∃ v t, a s = some (.returned v,t) ∧ out = (.normal (some v),{t with returned := true})) := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,hit,eq⟩ := unpack ok
    cases r with
    | normal slot => exact .inl ⟨slot,t,hit,(Option.some.inj eq).symm⟩
    | returned v => exact .inr ⟨v,t,hit,(Option.some.inj eq).symm⟩
    | _ => cases eq
  · rintro (⟨_,_,hit,rfl⟩|⟨_,_,hit,rfl⟩) <;> exact repack hit rfl

theorem another_ends (s : Store) :
    another s = some (.normal (some .undef),{s with another := true}) :=
  one_pass (a := fun t => some (.normal none,{t with another := true}))
    (s := s) (t := {s with another := true}) (slot := none) rfl _

theorem leaves_both {p : Form} {s t} (h : primary p s = some (.returned .undef,t)) :
    call (main p) s = some (.normal (some .undef),{t with returned := true}) :=
  call_iff.mpr (.inr ⟨_,t,forwarding h rfl _,rfl⟩)

theorem after_break {p : Form} {s t slot} (h : primary p s = some (.normal slot,t)) :
    main p s = some (.normal (some .undef),{t with another := true}) := by
  rw [main,follow,h]
  cases slot <;> rfl

end JsProof.Test262.JumpBlock
