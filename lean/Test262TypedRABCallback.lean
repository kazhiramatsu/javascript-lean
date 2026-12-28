import Test262TypedRABCallbackObserve

/-!
Every loop is checked for number and BigInt. Instantiate the result
at each constructor in the helper order, fresh for every pass. The
small RAB allocation and resize must be available in the host.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open IteratorResizeCallback (Case Handler Reply Expected)
open IteratorResizeCallback (Physical physical concrete phase handle callbackId)
open TypedArrays.Callback (Plan Traversal)

def check (c : Case) : Bool :=
  decide (c.view.region.endPos ≤ 4 ∧ c.change.size ≤ 8) &&
    (evaluate c false && evaluate c true)

structure Callback (c : Case) (le : Bool) (e : Element) : Prop where
  receiver : (c.view.region.view e).offset % e.bytes = 0 ∧ (c.view.region.view e).Fits (4*e.bytes)
  result : ∃ z, Verified c (format e).big z
  fresh : ∃ mem, Fill e le 4 4 zeros mem
  bytes : ∀ mem, Fill e le 4 4 zeros mem →
    ∃ after z, ∀ derived, Execution c e le (extent e 4 mem) after derived z

structure Checked (c : Case) : Prop where
  setup : c.view.region.endPos ≤ 4 ∧ c.change.size ≤ 8
  executes : ∀ big, ∃ z, Verified c big z
  helper : ∀ le enabled,
    TypedArrayFamily.Visits (Callback c le) (ForOf.Resize.constructors enabled)

variable {c : Case} {p : Program}

theorem case_iff : check c = true ↔ Checked c := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,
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
      (by decide) (Nat.le_refl _) zeros,?_⟩
    intro mem init
    obtain ⟨z,steps⟩ := run (format e).big
    obtain ⟨after,both⟩ := physical (c:=c) ok.2 init
    exact ⟨after,z,execute ok.1 steps both⟩
  · intro checked
    exact ⟨checked.setup,checked.executes false,checked.executes true⟩

def verify (p : Program) := !p.cases.isEmpty && p.cases.all check

inductive Runs : List Case → Prop where
  | endLoops : Runs []
  | loop : Checked current → Runs more → Runs (current :: more)

theorem loops {xs : List Case} : xs.all check = true ↔ Runs xs := by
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
end JsProof.Test262.TypedRABCallback
