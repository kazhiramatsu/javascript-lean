import Test262SmTypedOffsetMethods

/-!
For native constructors the marker and sort view share the supplied buffer. For wrappers the two fresh SharedArrayBuffers differ from each other and from the supplied block. Both projections use the actual view offset on the full allocation. Every invocation and subsequent assertion is interleaved with its array iterator step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


open TypedArrayStates (firstId secondId callbackId)

def supplied (c : Ctor) := if c.shared then callbackId else bufferId
def lead (c : Ctor) := if c.shared then secondId else bufferId

def mark (c : Ctor) (n : Nat) :=
  view c.element (n+1) 0 1 firstId (lead c)

def area (c : Ctor) (n : Nat) :=
  view c.element (n+1) c.element.bytes n targetId bufferId

def layout (c : Ctor) (n : Nat) := projected c.element c.element.bytes n

def capacity (c : Ctor) (n : Nat) := (n+1)*c.element.bytes

theorem disjoint (c : Ctor) (n : Nat) : Before (mark c n) (area c n) := by
  cases shared : c.shared with
  | true => left;rw [mark,lead,shared];exact (by decide : secondId ≠ bufferId)
  | false =>
    right
    change 0 + c.element.bytes ≤ c.element.bytes
    rw [Nat.zero_add];exact Nat.le_refl _

structure Shapes (c : Ctor) (n : Nat) : Prop where
  binding : SmTypedShell.Bound c
  tail : Allocation c (n+1) c.element.bytes n targetId bufferId (supplied c)
  first : Allocation c (n+1) 0 1 firstId (lead c) (supplied c)
  shared : c.shared = true → supplied c ≠ bufferId ∧ lead c ≠ bufferId ∧ lead c ≠ supplied c
  plain : c.shared = false → supplied c = bufferId ∧ lead c = bufferId
  separate : Before (mark c n) (area c n)

variable {c : Ctor}

theorem shapes (ok : Numeric c.element) (small : n ≤ 1024) (fits : Fits c.element (n+1)) :
    Shapes c n := by
  have many := Nat.le_trans small (by decide : 1024 ≤ 4096)
  have room := Nat.le_trans (Nat.succ_le_succ small) (by decide : 1024+1 ≤ 4096)
  have first : 0 + 1*c.element.bytes ≤ (n+1)*c.element.bytes := by
    rw [Nat.zero_add,Nat.one_mul,Nat.succ_mul];exact Nat.le_add_left _ _
  have after : c.element.bytes + n*c.element.bytes ≤ (n+1)*c.element.bytes := by
    rw [Nat.succ_mul,Nat.add_comm]; exact Nat.le_refl _
  have shared : c.shared = true → supplied c ≠ bufferId ∧ lead c ≠ bufferId ∧ lead c ≠ supplied c :=
    fun h => by rw [supplied,lead,h];decide
  have plain : c.shared = false → supplied c = bufferId ∧ lead c = bufferId :=
    fun h => by rw [supplied,lead,h];exact ⟨rfl,rfl⟩
  exact ⟨SmTypedShell.bound c,
    allocated _ ok _ _ _ _ _ _ fits room many (Nat.mod_self _) after
      (fun h => Ne.symm (shared h).1) (fun h => (plain h).1.symm),
    allocated _ ok _ _ _ _ _ _ fits room (by decide) (Nat.zero_mod _) first
      (fun h => (shared h).2.2) (fun h => (plain h).2.trans (plain h).1.symm),
    shared,plain,disjoint c n⟩

structure Row (n : Nat) (c : Ctor) : Prop where
  layoutOK : Shapes c n
  calls : ∀ le, ∃ s t u, Twice (mark c n) (area c n) n le s t u ∧
    Inner (mark c n) (layout c n) (capacity c n) n le s u

theorem row (member : c ∈ roster .any) (small : n ≤ 1024) (fits : Fits c.element (n+1)) :
    Row n c := by
  have ok := SmTypedDense.numeric _ (SmTypedClone.numeric member).2
  have built := shapes ok small fits
  refine ⟨built,?_⟩
  intro le
  obtain ⟨s,t,u,run⟩ := twice built.separate ok ok built.first.result.size
    built.tail.result.size small le
  exact ⟨s,t,u,run,interleaved built.tail.result.fit run⟩

end JsProof.Test262.SmTypedOffset
