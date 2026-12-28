import Test262IteratorResizeCallbackLog

/-!
One case is checked for both numerical representations. For every
constructor supplied by the helper, transfer the event trace to a
freshly initialized physical buffer, with no restriction on endianness.
The host must permit this tiny buffer allocation and resize.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)
def Case.check (c : Case) : Bool :=
  decide (c.view.region.endPos ≤ 4 ∧ c.change.size ≤ 8) &&
    (c.evaluate false && c.evaluate true)

structure Callback (c : Case) (le : Bool) (e : Element) : Prop where
  receiver : (c.view.region.view e).offset % e.bytes = 0 ∧ (c.view.region.view e).Fits (4*e.bytes)
  result : ∃ z, Verified c (format e).big z
  fresh : ∃ mem, Fill e le 4 4 zeros mem
  bytes : ∀ mem, Fill e le 4 4 zeros mem →
    ∃ after, Physical c e le (extent e 4 mem) after
  receiverTest : c.handler.answer = .typedZero →
    ∀ derived cell, zeroOf e derived = some (c.handler.answer.value (format e).big cell)

structure Checked (c : Case) : Prop where
  setup : c.view.region.endPos ≤ 4 ∧ c.change.size ≤ 8
  executes : ∀ big, ∃ z, Verified c big z
  helper : ∀ le enabled,
    TypedArrayFamily.Visits (Callback c le) (ForOf.Resize.constructors enabled)

variable {c : Case} {p : Program}

theorem case_iff : c.check = true ↔ Checked c := by
  rw [Case.check,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,
    evaluate_iff,evaluate_iff]
  constructor
  · rintro ⟨ok,number,bigint⟩
    have run : ∀ big, ∃ z, Verified c big z := by
      intro big
      cases big
      · exact number
      · exact bigint
    refine ⟨ok,run,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
    intro e _
    refine ⟨IteratorResize.construct ok.1 e,run _,IteratorResize.fill e le
      (by decide) (Nat.le_refl _) zeros,fun _ writes => physical ok.2 writes,?_⟩
    intro eq d x
    rw [eq]
    exact typed_zero e d x
  · intro checked
    exact ⟨checked.setup,checked.executes false,checked.executes true⟩

def Program.both (p : Program) := !p.cases.isEmpty && p.cases.all Case.check

inductive Runs : List Case → Prop where
  | endLoops : Runs []
  | loop : Checked current → Runs more → Runs (current :: more)

theorem loops {xs : List Case} : xs.all Case.check = true ↔ Runs xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ => .endLoops,fun _ => rfl⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true,case_iff,ih]
    constructor
    · rintro ⟨run,more⟩;exact .loop run more
    · intro ok;cases ok with
      | loop run more => exact ⟨run,more⟩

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
end JsProof.Test262.IteratorResizeCallback
