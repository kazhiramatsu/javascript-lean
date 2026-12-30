import Test262StringIteratorForeignSlots
import Test262IteratorLookup
import ObjectLineage

/-! Resolve Symbol.iterator on the original string and both next
and call on the home side. Object.getPrototypeOf returns the shared
ordinary prototype, which has no entry in the slot table. Retain
the first allocation while creating the second local iterator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringIteratorForeign
open Objects
open Objects.Strings.Iteration
open StringIteration (initial Frame install start observed)
open StringScripts (World getter)
open Values (Text Datum)
open StringIteration (call advance prototype)
open StringMethodLoan (Resolved)

def identity (side : Side) (f : Frame) : Ref := ⟨side,f.id⟩

def here (s : Text) := start s
def later (s t : Text) := install (here s).heap (.ready t)

def one (s : Text) : Slots := [(identity .home (here s), (here s).cursor)]
def two (s t : Text) : Slots :=
  (identity .home (later s t),(later s t).cursor) :: one s
def both (s t u : Text) : Slots :=
  (identity .guest (start u),(start u).cursor) :: two s t

structure Created (h : World) (s : Text) (f : Frame) : Prop where
  symbol : IteratorLookup.Found h (Strings.Composition.text s) h
  input : Creates StringCalls.ops h (Strings.Composition.text s) (.normal (.ready s),h)
  allocation : f = install h (.ready s)
  fresh : h.node f.id = none
  parent : f.heap.node f.id = some (StringScripts.proto prototype)

theorem first (ok : Text.Representable s) : Created initial s (start s) :=
  ⟨IteratorLookup.found rfl,(StringIteration.started ok).input,
    rfl,(StringIteration.started ok).fresh,(StringIteration.started ok).parent⟩

theorem second (s : Text) (ok : Text.Representable t) :
    Created (here s).heap t (later s t) :=
  ⟨IteratorLookup.found rfl,string_input ok _ _,rfl,
    (here s).heap.allocate_fresh (StringScripts.proto prototype),
    (here s).heap.node_allocate (StringScripts.proto prototype)⟩

def Borrowed (f : Frame) : Prop :=
  Resolved advance f.heap (.object f.id) f.heap ∧ Resolved call f.heap advance.value f.heap

theorem method (s t : Text) : Borrowed (here s) ∧ Borrowed (later s t) :=
  ⟨⟨StringMethodLoan.resolved rfl,StringMethodLoan.resolved rfl⟩,
    ⟨StringMethodLoan.resolved rfl,StringMethodLoan.resolved rfl⟩⟩

theorem distinction (s t u : Text) :
    identity .home (here s) ≠ identity .home (later s t) ∧
    identity .home (here s) ≠ identity .guest (start u) ∧
    identity .home (later s t) ≠ identity .guest (start u) :=
  ⟨fun h => (of_decide_eq_true (show decide ((here s).id ≠ (later s t).id) = true from rfl)) (congrArg Ref.id h),
    separated _ _,separated _ _⟩

def parentRef : Ref := ⟨.home,prototype⟩

def Rejected (s : Text) : Prop :=
  Lineage.objectGet StringCreation.boxes (here s).heap (.object (here s).id) =
    some (.normal (.object prototype),(here s).heap) ∧
  lookup parentRef (one s) = none ∧ borrow parentRef (one s) = (.typeError,one s)

theorem rejected (s : Text) : Rejected s := ⟨rfl,rfl,absent rfl⟩

theorem live (s t u : Text) (r : Reply) (move : Advances (.ready u) r) :
    ∃ next, borrow (identity .guest (start u)) (both s t u) = (.normal r,next) ∧
      lookup (identity .guest (start u)) next = some r.after ∧
      lookup (identity .home (here s)) next = some (.ready s) ∧
      lookup (identity .home (later s t)) next = some (.ready t) := by
  have slots : lookup (identity .guest (start u)) (both s t u) = some (.ready u) := rfl
  obtain ⟨q,n,result,step,changed,kept⟩ := resumed slots
  cases step.unique move
  obtain ⟨_,old,new⟩ := distinction s t u
  exact ⟨n,result,changed,kept _ old,kept _ new⟩

end JsProof.Test262.StringIteratorForeign
