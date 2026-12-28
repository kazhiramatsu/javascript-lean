import Test262IteratorResizeSyntax

/-!
Each source loop allocates a fresh buffer for every constructor.
CompareArray on entry lists checks each expected row separately.
The proof additionally requires equal lengths, and an asserted throw
must arise during next, before the helper would inspect a null list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead Witness View)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion observed load)
open TypedArrayResize (format)


def Case.plan (a : Case) : Plan := ⟨a.src.region,a.kind,some a.change⟩

def Expected.valid (z : Final) : Expected → Prop
  | .raises => z.1 = .typeError
  | .rows xs => z.1 = .complete ∧ z.2.rev.reverse = xs

def Expected.check (z : Final) : Expected → Bool
  | .raises => decide (z.1 = .typeError)
  | .rows xs => decide (z.1 = .complete ∧ z.2.rev.reverse = xs)

theorem expected_iff {z : Final} {q : Expected} :
    q.check z = true ↔ q.valid z := by
  cases q <;> rw [Expected.check,Expected.valid,decide_eq_true_eq]

def Case.check (a : Case) : Bool :=
  decide (a.src.region.endPos ≤ 4) &&
  (run a.plan (written 4)).any fun z => z.2.resized && a.wanted.check z

structure Callback (a : Case) (z : Final) (le : Bool) (e : Element) : Prop where
  receiver : (a.src.region.view e).offset % e.bytes = 0 ∧ (a.src.region.view e).Fits (4*e.bytes)
  methodCall : IteratorIndexed.invoke heap true owner (method a.kind) = some (iterator a.kind)
  concrete : (∃ mem, Fill e le 4 4 zeros mem) ∧
    ∀ mem, Fill e le 4 4 zeros mem →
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
  rw [Case.check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨small,ok⟩
    cases ran : run a.plan (written 4) with
    | none => rw [ran] at ok;cases ok
    | some z =>
      rw [ran] at ok
      obtain ⟨changed,test⟩ := Bool.and_eq_true_iff.mp
        (show (z.2.resized && a.wanted.check z) = true from ok)
      refine ⟨_,small,ran,changed,expected_iff.mp test,fun le enabled =>
        TypedArrayFamily.visits_iff.mpr ?_⟩
      intro e _
      refine ⟨construct small e,(borrowed _).1,fill e le (by decide) (Nat.le_refl _) zeros,?_⟩
      intro mem writes
      exact (execution (writes.image (by decide)) ran).2
  · rintro ⟨z,done⟩
    refine ⟨done.setup,?_⟩
    rw [done.execution]
    exact Bool.and_eq_true_iff.mpr ⟨done.resized,expected_iff.mpr done.asserts⟩

theorem Checked.unique {z u : Final} (x : Checked a z) (y : Checked a u) : z = u :=
  Option.some.inj (x.execution.symm.trans y.execution)

def Program.both (p : Program) := !p.cases.isEmpty && p.cases.all Case.check

inductive Runs : List Case → Prop where
  | endLoops : Runs []
  | loop : Checked c z → Runs more → Runs (c :: more)

theorem loops {xs : List Case} : xs.all Case.check = true ↔ Runs xs := by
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

theorem check_iff : p.both = true ↔ Passed p := by
  rw [Program.both,Bool.and_eq_true,loops,Passed]
  cases p.cases with
  | nil => exact ⟨(fun empty => by cases empty.1),fun empty => False.elim (empty.1 rfl)⟩
  | cons x xs => exact ⟨fun ok => ⟨(by intro bad;cases bad),ok.2⟩,fun ok => ⟨rfl,ok.2⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.IteratorResize
