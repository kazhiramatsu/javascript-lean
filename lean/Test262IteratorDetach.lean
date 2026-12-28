import Test262IteratorDetachLoop

/-!
The outer loop runs one callback per supported constructor for
every enabled mutable factory. One symbolic size proof covers all of
the factory combinations, including optional Float16 and resize.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features Visits visits_iff)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArraySetup (Request Built Detached factories tracks)
open KeyedTable.Read (take number datum)


def Program.run (p : Program) : Option Counter := do
  guard (decide (0 < p.count ∧ p.count ≤ 4096))
  let z ← increment p.initial
  guard (decide (p.expected = .number z))
  return z

def Program.both (p : Program) := p.run.isSome

structure Passed (p : Program) (z : Counter) : Prop where
  range : 0 < p.count ∧ p.count ≤ 4096
  sum : increment p.initial = some z
  observed : p.expected = .number z
  helper : ∀ (flags : Features) (float16 : Bool),
    factories .mutable flags ≠ [] ∧ Family.elements float16 .all ≠ [] ∧
    ∀ f ∈ factories .mutable flags, Visits (Loop p z f) (Family.elements float16 .all)

variable {p : Program} {z h : Counter}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    unfold Program.run at ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    have range := of_decide_eq_true (guarded seen)
    obtain ⟨_,sum,ok⟩ := unpack ok
    obtain ⟨_,test,ok⟩ := unpack ok
    have eq := of_decide_eq_true (guarded test)
    cases ok
    refine ⟨range,sum,eq,fun flags float16 =>
      ⟨TypedArraySetup.nonempty _ _,Family.nonempty _ _,?_⟩⟩
    intro f mem
    exact visits_iff.mpr (fun k _ => run_loop range.1 range.2 sum mem k)
  · intro done
    unfold Program.run
    rw [decide_eq_true done.range]
    refine repack (x:=()) rfl (repack done.sum ?_)
    rw [decide_eq_true done.observed]; rfl

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorDetach
