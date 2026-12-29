import Test262KeyedResumeStep

/-!
A closed, synchronous Script leaves the final heap and each iterator's
cursor in its result. A pending unsupported operation is never treated
as the TypeError required by a negative assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedIterator (Iterator State View iterProto nextId method defaultView canonicalView)
open KeyedTable (Brand verifyRead verify_iff bound bound_iff)
open ObjectBox (World)
open Keyed (Cursor Scan)
open Generator (Phase Located Valid)

def run (x : String) (s : State) : List Action → Option State
  | [] => some s
  | a::xs => do run x (← step s x a) xs

inductive Steps (x : String) : State → List Action → State → Prop
  | nil : Steps x s [] s
  | next : Step s x t a → Steps x t xs z → Steps x s (a::xs) z

def execute (p : Program) : Option State := do
  run p.name (← prepare p) p.body

def Completed (p : Program) (z : State) :=
  ∃ s, Prepared p s ∧ Steps p.name s p.body z

def verify (p : Program) := (execute p).isSome

variable {s z : State} {x : String} {p : Program} {xs : List Action}

theorem run_iff : run x s xs = some z ↔ Steps x s xs z := by
  constructor
  · intro h
    induction xs generalizing s with
    | nil => cases h;exact .nil
    | cons a xs ih =>
      obtain ⟨_,start,rest⟩ := unpack h
      exact .next (step_iff.mp start) (ih rest)
  · intro h
    induction h with
    | nil => rfl
    | next first _ rest => exact repack (step_iff.mpr first) rest

theorem execute_iff : execute p = some z ↔ Completed p z := by
  constructor
  · intro h
    obtain ⟨_,made,rest⟩ := unpack h
    exact ⟨_,prepared_iff.mp made,run_iff.mp rest⟩
  · rintro ⟨_,made,ran⟩
    exact repack (prepared_iff.mpr made) (run_iff.mpr ran)

theorem Completed.unique (a : Completed p s) (b : Completed p z) : s = z :=
  Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

theorem verified : verify p = true ↔ ∃ z, Completed p z := by
  constructor
  · intro yes
    cases hit : execute p with
    | none => rw [verify,hit] at yes;cases yes
    | some z => exact ⟨_,execute_iff.mp hit⟩
  · rintro ⟨_,done⟩;rw [verify,execute_iff.mpr done];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Completed p z

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨_,ran⟩ := verified.mp yes
  exact ⟨_,_,_,lexedWith lexAll bind comment lex mode,read,ran⟩

end JsProof.Test262.KeyedResume
