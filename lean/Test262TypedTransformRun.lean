import Test262TypedTransformLoop
import Test262TypedTransformSpecies
import Test262TypedTransformGet

/-!
Execution certificates. The species realm records local object identities. The brand store explicitly allocates distinct receiver and result buffers in the same store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image)
open Projection (Creates)

def Trial.extra (t : Trial) : Bool :=
  match t.goal with
  | .noExtras _ => true
  | _ => false

def Tagged (t : Trial) :=
  t.extra = true →
    Objects.Set TypedSpecies.call Projection.start 0 Projection.foo (num 42) (.object 0) 4
      (.normal true,Projection.middle) ∧
    Objects.Set TypedSpecies.call Projection.middle 0 Projection.bar (num 1) (.object 0) 4
      (.normal true,Projection.before true)

inductive Order (q : Trial) (a : Snapshot) (xs ys : Column) (log : History) : Prop where
  | map : q.mapped = true → ys.length = xs.length →
      Creates a.record q.extra xs.length →
      Mapped a q.body (fresh a.record.view.element ys.length) 0 xs ys [] log →
      Order q a xs ys log
  | filter : q.mapped = false →
      Filtered a q.body 0 xs ys → Creates a.record q.extra ys.length →
      Writes (fresh a.record.view.element ys.length) a.little 0 ys ys [] log →
      Order q a xs ys log

def Check.Holds (xs ys : Column) : Check → Prop
  | .separate => True
  | .count n | .independent n | .noExtras n => ys.length = n
  | .blank n => xs = [] ∧ ys.length = n
  | .same => ys = xs
  | .values zs | .indices zs => ys = zs

theorem held {g : Check} {xs ys : Column} (eq : g.agrees xs ys = true) : g.Holds xs ys := by
  cases g <;> simp only [Check.Holds,Check.agrees,decide_eq_true_eq] at * <;> exact eq

structure Completed (q : Trial) (area : Area) (a : Snapshot) (xs : Column)
    (l : Layout) (cap : Nat) : Prop where
  openCall : TypedAnswer.Opens q.opening l cap
  setup : Tagged q
  harness : q.goal.area = area
  freshId : a.record.id ≠ TypedSpecies.resultId ∧ a.record.view.buffer ≠ TypedSpecies.outputBuffer
  answer : ∃ ys log, Order q a xs ys log ∧
    Stored a.record.view.element ys.length a.little ys ys log ∧
    Accessed l cap ys.length ∧ q.goal.Holds xs ys

variable {p : Program} {a : Snapshot} {q : Trial} {k : Element} {area : Area}
  {l : Layout} {cap : Nat} {f : Factory} {flags : Features} {half : Bool}

theorem complete (valid : q.good area p.family p.xs = true)
    (data : Image a p.xs) (free : Independent a.record 0)
    (eq : a.record.view.element = k) (slot : k ∈ p.family.elements true)
    (retained : normalize k p.xs = some p.xs)
    (fits : l.view.Fits cap) : Completed q area a p.xs l cap := by
  unfold Trial.good at valid
  cases outcome : q.values p.xs with
  | none => rw [outcome] at valid;cases valid
  | some ys =>
    rw [outcome] at valid
    dsimp only [Option.any] at valid
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at valid
    obtain ⟨⟨⟨method,small,count⟩,test⟩,normal⟩ := valid
    have ok : normalize a.record.view.element ys = some ys := by
      rw [eq]
      cases normal with
      | inl same =>
        rw [of_decide_eq_true same]
        exact retained
      | inr all => exact of_decide_eq_true ((checked_all _ _).mp all k slot)
    obtain ⟨log,written⟩ := TypedSameType.completed small rfl ok a.little
    refine ⟨TypedAnswer.opens q.opening fits,fun _ => Projection.added.2.2,method,free,
      ys,log,?_,written,accesses _ _ _,held test⟩
    cases state : q.mapped
    · rw [Trial.values,state] at outcome
      exact .filter state (filters (reads data) outcome) (Projection.creates ..) written.writes
    · rw [Trial.values,state] at outcome
      exact .map state (count state) (Projection.creates ..)
        (maps (reads data) outcome written.writes)

def Executed (area : Area) (p : Program) (k : Element) (f : Factory) (le : Bool) :=
  let s := p.seed.source.sample k
  ∃ mem, Made p.seed.source k f le mem ∧ Image (s.snapshot k f le mem) p.xs ∧
    Every (fun q => Completed q area (s.snapshot k f le mem) p.xs
      (s.request.layout k f) (s.request.capacity k)) p.calls.trials

theorem executed (ok : verify area p = true) (off : flags.immutable = false)
    (mem : f ∈ flags.factories) (kind : k ∈ p.family.elements half) (le : Bool) :
    Executed area p k f le := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨small,_⟩,prepared⟩,normalized⟩,checks⟩ := ok
  have included := (p.family.admitted k true).mpr ⟨((p.family.admitted k half).mp kind).1,.inl rfl⟩
  have source := (checked_all _ _).mp prepared k included
  rw [Program.ready,Bool.and_eq_true,decide_eq_true_eq] at source
  have retained : normalize k p.xs = some p.xs :=
    of_decide_eq_true ((checked_all _ _).mp normalized k included)
  have selected : f ∈ TypedCtorNew.options p.seed.source.via flags := by
    rw [Seed.via];exact mem
  obtain ⟨bytes,ready⟩ := TypedCtorNew.made (flags:=flags) source.1 (fun _ => off) selected le
  have view := ready.columns
  rw [source.2] at view
  have request := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source.1).1).1
  have fits := TypedArraySetup.in_bounds request f
  have data : Image ((p.seed.source.sample k).snapshot k f le bytes) p.xs :=
    ⟨view.1,TypedSpan.indexed view.1 small view.2⟩
  have free : Independent ((p.seed.source.sample k).record k f) 0 :=
    ⟨show targetId ≠ TypedSpecies.resultId by decide,show bufferId ≠ TypedSpecies.outputBuffer by decide⟩
  exact ⟨bytes,ready,data,every fun t hit =>
    complete ((checked_all _ _).mp checks t hit) data free rfl included retained fits⟩
end JsProof.Test262.TypedTransform
