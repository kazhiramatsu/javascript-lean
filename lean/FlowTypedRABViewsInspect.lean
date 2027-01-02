import FlowTypedRABViewsDrain
import FlowTypedRABViewsOutput
import FlowTypedRABSequenceBatch

/-! A bad receiver fails while creating the iterator. In that case
there is no pull and a surrounding Array.from cannot start. A live
receiver performs all the reads before the output is inspected. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeViews
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (machine Code isolate require)
open Flow (Runs)
variable {k : IteratorResize.Kind} {r : Region} {p : IteratorResize.Plan}
  {e : Element} {le : Bool} {s u : IteratorResize.State} {b c : Block}
  {w : Level} {out : Answer} {x y : Row} {z : Final}
open IteratorRegrow (Views rows)
open TypedRABIterator (create table functionId)
open TypedRABViews (Query Expected)
open ResizeIteration (typedCall typed_iff Begins begins_iff Physical physical_iff)
open TypedIntrinsic (Read trace_iff)
variable {m : Buffer} {wrapped : Bool} {xs : List Nat} {vs : Views} {q : Query}

def Denied (r : Region) (e : Element) (b : Block) (k : IteratorResize.Kind) :=
  (∀ d, Read StringScripts.getter (table d) 0 (method k).property 4
    (.normal (.object (functionId k))) (table d)) ∧
  DataViewFlow.Trace (typedCall r e b k) () .typeError ()

theorem denied_iff : Denied r e b k ↔ TypedRABViews.Rejected r e b k wrapped := by
  rw [Denied,typed_iff]
  constructor
  · rintro ⟨look,failed⟩
    refine ⟨fun d => trace_iff.mp (look d),failed,?_⟩
    intro _
    rw [failed]
    exact fun _ _ => rfl
  · intro old
    exact ⟨fun d => trace_iff.mpr (old.lookup d),old.failed⟩

theorem short (image : Image e le m b) (failed : Denied r e b k) : m.size < r.endPos := by
  have err := typed_iff.mp failed.2
  apply Nat.lt_of_not_ge
  intro valid
  rw [create,TypedRABIterator.valid image valid] at err
  cases err

def Pulled (r : Region) (e : Element) (le : Bool) (m : Buffer)
    (b : Block) (k : IteratorResize.Kind) (xs : List Nat) :=
  Begins r e b k ∧
  (∃ z, Physical e le ⟨r,k,none⟩ {memory:=m} b (iterator k).active z b ∧
    z.1 = .complete ∧ z.2.rev.reverse = rows k 0 xs) ∧
  ∀ h : HeapState, ∃ u t, Stored h (some layout.array) (xs.map Indexed.number) u t

theorem pulled_iff : Pulled r e le m b k xs ↔ TypedRABViews.Collected r e le m b k xs := by
  constructor
  · rintro ⟨issued,⟨z,reads,seen⟩,built⟩
    refine ⟨begins_iff.mp issued,⟨z,physical_iff.mp reads,seen⟩,fun h => ?_⟩
    obtain ⟨u,t,ok⟩ := built h
    exact ⟨u,t,stored_iff.mp ok⟩
  · rintro ⟨issued,⟨z,reads,seen⟩,built⟩
    refine ⟨begins_iff.mpr issued,⟨z,physical_iff.mpr reads,seen⟩,fun h => ?_⟩
    obtain ⟨u,t,ok⟩ := built h
    exact ⟨u,t,stored_iff.mpr ok⟩

def Inspect (k : IteratorResize.Kind) (vs : Views) (e : Element) (le : Bool)
    (m : Buffer) (b : Block) (q : Query) :=
  Image e le m b ∧ k = q.kind ∧
    match q.expected with
    | .raised _ => Denied (vs.get q.view) e b k
    | .normal xs => Pulled (vs.get q.view) e le m b k xs

theorem inspect_iff : Inspect k vs e le m b q ↔ TypedRABViews.Inspected k vs e le m b q := by
  have base : TypedRABViews.Inspected k vs e le m b q ↔ Image e le m b ∧ k = q.kind ∧
      TypedRABViews.Observed k (vs.get q.view) e le m b q.expected :=
    ⟨fun a => ⟨a.image,a.kind,a.observed⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  rw [base,Inspect]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  cases q.expected with
  | raised => exact denied_iff
  | normal => exact pulled_iff

end JsProof.Test262.ResizeViews
