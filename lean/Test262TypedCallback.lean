import Test262TypedCallbackTrace
import Test262TypedCallbackRead

/-!
The pinned testTypedArray.js loop iterates factories before element
types. Both execution modes and all mutable factory combinations are
covered. The host guard excludes the non-2025 immutable-buffer factory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)


def Visit (p : Program) (mode little : Bool) (f : Factory) (k : Element) :=
  ∃ mem, Prepared p.sample k f little mem ∧
    Species (p.sample.request.layout k f) (.live (p.sample.request.capacity k)) ∧
    (∀ c ∈ p.calls, Run p mode c k f little mem)

inductive Factories (p : Program) (mode half little : Bool) : List Factory → Prop where
  | nil : Factories p mode half little []
  | next : Visits (Visit p mode little f) (p.family.elements half) →
      Factories p mode half little fs → Factories p mode half little (f :: fs)

structure Passed (p : Program) (mode : Bool) : Prop where
  nonempty : p.calls ≠ []
  constructors : ∀ flags : Features, flags.immutable = false →
    ∀ half little, Factories p mode half little flags.factories

theorem selected (p : Program) (flags : Features) (off : flags.immutable = false) :
    p.sample.options flags = flags.factories := by
  obtain ⟨iterable,resizable,immutable⟩ := flags
  cases off
  cases iterable <;> cases resizable <;> rfl

theorem ordered {p : Program} {mode half little : Bool} {fs : List Factory}
    (ready : ∀ f ∈ fs, Visits (Visit p mode little f) (p.family.elements half)) :
    Factories p mode half little fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    exact .next (ready f (.head _)) (ih fun x member => ready x (.tail f member))

theorem successful {p : Program} {mode : Bool}
    (nonempty : p.calls ≠ []) (input : p.sample.check = true)
    (tasks : verifyMode p mode = true) : Passed p mode := by
  refine ⟨nonempty,?_⟩
  intro flags off half le
  apply ordered
  intro f selectedFactory
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  rw [← selected p flags off] at selectedFactory
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared input member selectedFactory le
  refine ⟨mem,ready,identity _ _,?_⟩
  intro c occurs
  have checked := (Values.checked_all _ _).mp tasks c occurs
  have bound : p.cells.length ≤ Arrays.maxLength := by
    have kind := ((p.family.admitted k half).mp member).1
    have included := (p.family.admitted k true).mpr ⟨kind,.inl rfl⟩
    have ok := (Values.checked_all _ _).mp (Bool.and_eq_true_iff.mp input).2 k included
    have size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact Nat.le_trans (show p.cells.length ≤ 4096 from of_decide_eq_true size) (by decide)
  exact ran (confirmed checked) ready bound member

theorem sound {p : Program} (ok : verify p = true) (mode : Bool) : Passed p mode := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨live,built⟩,sloppy⟩,strict⟩ := ok
  have nonempty : p.calls ≠ [] := by
    intro empty
    rw [empty] at live
    cases live
  cases mode
  · exact successful nonempty built sloppy
  · exact successful nonempty built strict

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok strict⟩
end JsProof.Test262.TypedCallback
