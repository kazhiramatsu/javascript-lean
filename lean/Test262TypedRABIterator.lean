import Test262TypedRABIteratorStart

/-!
A successful direct typed iterator creation precedes all next requests.
A throwing helper must fail at next. Reaching its final assertion with
null as the expected list cannot by itself certify an exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open KeyedTable.Read (take word Reader)
open IteratorResize (Case Trace Final Fill Image written extent iterator heap owner method run)

structure Callback (a : Case) (z : Final) (le : Bool) (e : Element) : Prop where
  receiver : (a.src.region.view e).offset % e.bytes = 0 ∧ (a.src.region.view e).Fits (4*e.bytes)
  concrete : (∃ mem, Fill e le 4 4 zeros mem) ∧
    ∀ mem, Fill e le 4 4 zeros mem →
      Started a.src.region e (extent e 4 mem) a.kind ∧
      ∃ last, Trace e le a.plan {memory:=written 4} (extent e 4 mem)
        (iterator a.kind).active z last ∧ Image e le z.2.memory last

structure Checked (a : Case) (z : Final) : Prop where
  setup : a.src.region.endPos ≤ 4
  execution : run a.plan (written 4) = some z
  resized : z.2.resized = true
  asserts : a.wanted.valid z
  helper : ∀ le enabled,
    TypedArrayFamily.Visits (Callback a z le) (ForOf.Resize.constructors enabled)

variable {a : Case} {p : Program}

theorem case_iff : a.check = true ↔ ∃ z, Checked a z := by
  rw [IteratorResize.Case.check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨small,ok⟩
    cases ran : run a.plan (written 4) with
    | none => rw [ran] at ok;cases ok
    | some z =>
      rw [ran] at ok
      obtain ⟨changed,test⟩ := Bool.and_eq_true_iff.mp
        (show (z.2.resized && a.wanted.check z) = true from ok)
      refine ⟨_,small,ran,changed,IteratorResize.expected_iff.mp test,fun le enabled =>
        TypedArrayFamily.visits_iff.mpr ?_⟩
      intro e _
      refine ⟨IteratorResize.construct small e,IteratorResize.fill e le (by decide) (Nat.le_refl _) zeros,?_⟩
      intro mem writes
      have image := writes.image (by decide)
      exact ⟨started image small _, IteratorResize.trace (s:={memory:=written 4})
        image ran (iterator a.kind).active.heap⟩
  · rintro ⟨z,done⟩
    refine ⟨done.setup,?_⟩
    rw [done.execution]
    exact Bool.and_eq_true_iff.mpr ⟨done.resized,IteratorResize.expected_iff.mpr done.asserts⟩

theorem Checked.unique {z u : Final} (x : Checked a z) (y : Checked a u) : z = u :=
  Option.some.inj (x.execution.symm.trans y.execution)

def verify (p : Program) := !p.cases.isEmpty && p.cases.all IteratorResize.Case.check

inductive Runs : List Case → Prop where
  | endLoops : Runs []
  | loop : Checked c z → Runs more → Runs (c :: more)

theorem loops {xs : List Case} : xs.all IteratorResize.Case.check = true ↔ Runs xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ => .endLoops,fun _ => rfl⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true,case_iff,ih]
    constructor
    · rintro ⟨⟨z,run⟩,more⟩;exact .loop run more
    · intro ok;cases ok with
      | loop run more => exact ⟨⟨_,run⟩,more⟩

def Passed (p : Program) : Prop := p.cases ≠ [] ∧ Runs p.cases

theorem check_iff : verify p = true ↔ Passed p := by
  rw [verify,Bool.and_eq_true,loops,Passed]
  cases p.cases with
  | nil => exact ⟨(fun empty => by cases empty.1),fun empty => False.elim (empty.1 rfl)⟩
  | cons x xs => exact ⟨fun ok => ⟨(by intro bad;cases bad),ok.2⟩,fun ok => ⟨rfl,ok.2⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.TypedRABIterator
