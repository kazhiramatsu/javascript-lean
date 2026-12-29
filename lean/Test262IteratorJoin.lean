import Test262IteratorJoinRun
import Test262IteratorJoinScript
import Test262Reflexivity

/-!
Kernel-only Script profile for the Stage 3 Iterator Join draft,
October 10 2026. No claim of availability in a particular engine.
The trace includes every next, completion, abrupt close, and expected
statement observation in the decoded Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def execute (p : Program) : Option Memory := do run p p.actions (← setup p.init)
def verify (p : Program) := !p.actions.isEmpty && (execute p).isSome

def Passed (p : Program) : Prop :=
  IteratorDraft.Installed .join ∧ p.actions ≠ [] ∧
  ∃ h t, setup p.init = some h ∧ Trace p p.actions h t

theorem Completed.unique {p h x t u} (a : Completed p h x t) (b : Completed p h x u) :
    t = u := by
  cases a with
  | verify v =>
    cases b with
    | verify => rfl
    | invoke => cases v
  | invoke first left =>
    cases b with
    | verify v => cases v
    | invoke second right =>
      cases Option.some.inj (first.symm.trans second)
      cases left.unique right
      rfl

theorem Trace.unique {p xs h t u} (a : Trace p xs h t) (b : Trace p xs h u) : t = u := by
  induction a with
  | done => cases b; rfl
  | more left _ ih =>
    cases b with
    | more right rest =>
      cases left.unique right
      exact ih rest

theorem verified {p} (ok : verify p = true) : Passed p := by
  have nonempty : p.actions ≠ [] := by
    intro no
    rw [verify,no] at ok
    cases ok
  rw [verify,Bool.and_eq_true] at ok
  cases eq : execute p with
  | none => rw [eq] at ok;cases ok.2
  | some t =>
    obtain ⟨h,a,b⟩ := unpack eq
    exact ⟨IteratorDraft.installed _,nonempty,h,t,a,run_sound b⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IteratorJoin
