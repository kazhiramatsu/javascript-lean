import Test262TypedFromTruncateRun

/-!
ECMA-262 2025 §23.2.2.1. The complete trace observes construction
after exhaustion and all source deletions before the final write.
The last captured input must survive as an actual numeric property
of the fresh Int32Array. No assumptions about host endianness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromTruncate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Assign (indexKey lengthKey)
open TypedStaticGate (ordinary)
open TypedStaticGate.Id (typed fromFn src arrayProto)
open TypedFromEdit (Memory State Config Event emit unsupported)

open TypedArrays.Construction (Geometry Argument Constructs)
open TypedFromEdit (concreteParent)
open TypedStaticEdit (fresh)

def projection : TypedArrayStates.Layout := ⟨.int32,0,some 3⟩
def Program.expected (p : Program) := [p.a,p.b,p.c]

abbrev Completed (p : Program) (le : Bool) (z : End State) :=
  z.phase = .result ∧ z.status = .normal (.object (target z.heap)) ∧
  z.heap.extra.bad = false ∧ z.heap.extra.events.reverse = order p ∧
  z.heap.extra.dest.capacity = .live 12 ∧
  z.heap.extra.dest.count (layout le z.heap) = p.size

def test (p : Program) (le : Bool) : Bool :=
  match invoke p le with
  | none => false
  | some z => decide (Completed p le z) && removed z.heap &&
    TypedStaticEdit.cells z.heap.extra.dest (layout le z.heap) 0 p.expected

structure Facts (p : Program) (le : Bool) (z : End State) : Prop where
  called : Runs context (ops p le) (initial p) .start z
  trace : Completed p le z
  deleted : Emptied z.heap
  length : TypedGetter.Returned projection z.heap.extra.dest.capacity .length (number p.size)
  values : TypedStaticEdit.Seen z.heap.extra.dest (layout le z.heap) 0 p.expected

theorem length {le n} {h : Memory} (eq : h.extra.dest.count (layout le h) = n) :
    TypedGetter.Returned projection h.extra.dest.capacity .length (number n) := by
  subst n
  exact TypedArrayStates.inherited_getter (result:=.returned (number _)) rfl

theorem tested {p le} (ok : test p le = true) : ∃ z, Facts p le z := by
  unfold test at ok
  cases ran : invoke p le with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨checks,post⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨done,deleted⟩ := Bool.and_eq_true_iff.mp checks
    have result := of_decide_eq_true done
    exact ⟨z,TypedArrays.Static.sound ran,result,emptied deleted,
      length result.2.2.2.2.2,TypedStaticEdit.seen post⟩

abbrev Domain (p : Program) :=
  p.truncate = 0 ∧ p.size = 3 ∧ p.expected = [p.left,p.middle,p.right]

def verify (p : Program) := decide (Domain p) && test p false && test p true

structure Passed (p : Program) : Prop where
  inputs : Domain p
  lookup : Lookup p
  orders : ∀ le, ∃ z, Facts p le z

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨pre,little⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,big⟩ := Bool.and_eq_true_iff.mp pre
  refine ⟨of_decide_eq_true eq,lookup p,?_⟩
  intro le
  cases le
  · exact tested big
  · exact tested little

theorem retained {p : Program} (ok : Passed p) (le : Bool) :
    ∃ z : End State, Runs context (ops p le) (initial p) .start z ∧
      Emptied z.heap ∧ ∀ fn fuel,
        TypedArrayIndex.fetch fn (z.heap.extra.dest.snap (layout le z.heap))
          z.heap (indexKey 2) (.object (target z.heap)) fuel =
          some (.normal (number p.right),z.heap) := by
  obtain ⟨z,result⟩ := ok.orders le
  refine ⟨z,result.called,result.deleted,?_⟩
  have seen := result.values
  rw [ok.inputs.2.2] at seen
  cases seen with
  | step _ tail =>
    cases tail with
    | step _ last =>
      cases last with
      | step third _ => exact third State z.heap

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedFromTruncate
