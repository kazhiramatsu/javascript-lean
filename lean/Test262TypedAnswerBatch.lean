import Test262TypedAnswerTrace

/-!
Connect each source seed, including length constructors, to the same
physical snapshot for all trials. Constructors are visited in helper order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswer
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

structure Done (b : Batch) (family : Family) (k : Element) (f : Factory) (le : Bool) : Prop where
  present : b.calls.isEmpty = false
  source : ∃ mem, Made b.seed.source k f le mem ∧
    (let s := b.seed.source.sample k
     let q := s.request
     Every (fun t => Opens t (q.layout k f) (q.capacity k) ∧
       ∃ out, Observed (b.seed.cells family) t (s.snapshot k f le mem) out) b.calls)

theorem done {b : Batch} {fam : Family} {k : Element} {f : Factory} {flags : Features}
    {half : Bool} (ok : b.valid fam = true) (off : flags.immutable = false)
    (mem : f ∈ flags.factories) (kind : k ∈ fam.elements half) (le : Bool) :
    Done b fam k f le := by
  dsimp only [Batch.valid] at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨short,live⟩,valid⟩,ran⟩ := ok
  have included := (fam.admitted k true).mpr ⟨((fam.admitted k half).mp kind).1,.inl rfl⟩
  have choice := (checked_all _ _).mp valid k included
  rw [Bool.and_eq_true,decide_eq_true_eq] at choice
  have selected : f ∈ TypedCtorNew.options b.seed.source.via flags := by
    rw [Seed.via];exact mem
  obtain ⟨bytes,ready⟩ := TypedCtorNew.made (flags:=flags) choice.1 (fun _ => off) selected le
  have view := ready.columns
  rw [choice.2] at view
  have request := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp choice.1).1).1
  have fits := TypedArraySetup.in_bounds request f
  exact ⟨live,bytes,ready,every fun t hit =>
    ⟨opens _ fits,observed short ((checked_all _ _).mp ran t hit) view⟩⟩

structure Program where
  family : Family
  tasks : List Batch
  deriving Repr, Lean.ToExpr

def verify (p : Program) :=
  !p.tasks.isEmpty && p.tasks.all (Batch.valid p.family)

structure Passed (p : Program) : Prop where
  present : p.tasks.isEmpty = false
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun k => Every (fun b => Done b p.family k f le) p.tasks)
      (p.family.elements half)) flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,fun flags off half le => every fun f mem =>
    TypedArrayFamily.visits_iff.mpr fun k kind => every fun b hit =>
      done (flags:=flags) ((checked_all _ _).mp ok.2 b hit) off mem kind le⟩
end JsProof.Test262.TypedAnswer
