import Test262ClassDescriptorSteps

/-!
Strict and sloppy callers share the normal-write rules of this profile.
Every class method is strict. Failed writes and missing variables are
outside the normal fragment in either mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


def Program.run (p : Program) := executeAll p (initial p.variables) p.commands
def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) :=
  p.helper = helpers ∧ ∃ z, Steps p (initial p.variables) p.commands z

variable {p : Program} {helpers : Bool}

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
    | some z => exact ⟨helper,z,steps_iff.mp ran⟩
  · rintro ⟨helper,_,steps⟩
    exact ⟨helper,by rw [Program.run,steps_iff.mpr steps];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.ClassDescriptor
