import Test262SmTypedEndSite

/-!
Every value and done observation is checked with the actual SameValue predicate. The gate additionally requires faithful integer storage in every tested constructor. The two calls that must throw are tracked in the enclosing loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

structure Expect where
  value : Option Nat
  done : Bool
  deriving DecidableEq, Lean.ToExpr

def expectValue (n : Nat) : Expect := ⟨some n,false⟩
def expectEnd : Expect := ⟨none,true⟩
def Expect.item (x : Expect) : V := x.value.elim .undef num

structure Program where
  count : Nat
  first : Nat
  second : Nat
  completed : List Expect
  full : List Expect
  partialRun : List Expect
  deriving Lean.ToExpr

def Program.x (p : Program) := cell p.first
def Program.y (p : Program) := cell p.second
def Program.entries (p : Program) := [p.x,p.y]
def Program.firstOnly (p : Program) := [expectValue p.first]
def Program.both (p : Program) := [expectValue p.first,expectValue p.second]
def Program.all (p : Program) := p.both ++ [expectEnd,expectEnd]

def approved (p : Program) := decide (p.count = 2) && SmTypedOffset.widths p.count &&
  SmTypedClone.accepts p.entries &&
  decide (p.completed = p.all ∧ p.full = p.both ∧ p.partialRun = p.firstOnly)

def Compared (x y : Expect) :=
  HarnessSelf.equal x.item y.item = true ∧ HarnessSelf.equal (flag x.done) (flag y.done) = true

inductive ComparedAll : List Expect → List Expect → Prop where
  | nil : ComparedAll [] []
  | next : Compared a b → ComparedAll xs ys → ComparedAll (a::xs) (b::ys)

theorem compared (same : xs = ys) : ComparedAll xs ys := by
  cases same
  induction xs with
  | nil => exact .nil
  | cons _ _ ih =>
    exact .next ⟨(HarnessSelf.same_iff ..).mpr rfl,(HarnessSelf.same_iff ..).mpr rfl⟩ ih

structure Checks (p : Program) : Prop where
  count : p.count = 2
  widths : ∀ e, Fits e p.count
  values : Accepted p.entries
  shape : p.completed = p.all ∧ p.full = p.both ∧ p.partialRun = p.firstOnly
  endChecks : ComparedAll p.all p.completed
  lastChecks : ComparedAll p.both p.full
  firstChecks : ComparedAll p.firstOnly p.partialRun

theorem checks_iff : approved p = true ↔ Checks p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    SmTypedOffset.widths_iff,SmTypedClone.accepts_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨count,width⟩,exactValues⟩,hs⟩
    exact ⟨count,width,exactValues,hs,compared hs.1.symm,compared hs.2.1.symm,
      compared hs.2.2.symm⟩
  · exact fun h => ⟨⟨⟨h.count,h.widths⟩,h.values⟩,h.shape⟩

structure Exercise (p : Program) (c : Ctor) (r : Route) : Prop where
  select : Selected c r
  allChecks : Checks p
  memory : ∀ le, ∃ t, Scenario c.element p.x p.y le t
  transfer : (Buffers.Slots.array (p.count*c.element.bytes) none).detach = some (.detached none)

theorem exercise (ok : Checks p) (member : c ∈ roster .native) (r : Route) :
    Exercise p c r := by
  have widths := ok.widths c.element
  rw [ok.count] at widths
  exact ⟨selected _ _,ok,scenario (allocated (by decide) widths)
    (ok.values.every c.element (numeric member).1),rfl⟩

end JsProof.Test262.SmTypedEnd
