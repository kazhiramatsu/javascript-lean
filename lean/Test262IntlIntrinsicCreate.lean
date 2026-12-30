import Test262IntlIntrinsicRealm
import Test262IntlRangeErrorsSetup
import ObjectIntlEmptyOptionsFresh

/-!
The intrinsic constructor is a realm slot, not the value of Intl[name] after the hook. The common object creation phase consumes the cached constructor's prototype, canonicalizes the explicit or omitted locale and creates a null-prototype option object. The theorem can be replayed on each heap extension, including successive Date calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Objects.Intl
open Intl.Intrinsic (Route)
open Options (ascii field)
open IntlConstruction (ctor proto objectProto root)
open IntlRangeErrors (Setup)
open EmptyOptions (Clean clean fresh)

variable {k : Route} {h : Memory} {p : Bool}

structure Live (k : Route) (p : Bool) (h : Memory) : Prop where
  ctorStored : h.node ctor = some (IntlConstruction.constructor k.service)
  host : h.node objectProto = some (if p then altered k else obj)
  published : h.node root = some (if p then IntlConstruction.names k.service else tainted k)

theorem live (k p) : Live k p (frame k p) := by
  cases k <;> cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem Live.later (a : Live k p h) (o : Object) : Live k p (h.allocate o).2 :=
  ⟨Heap.allocate_preserves a.ctorStored o,Heap.allocate_preserves a.host o,
   Heap.allocate_preserves a.published o⟩

def made (h : Memory) := (h.allocate (ConstructorRealm.instanceObject proto)).2
def canonical (k : Route) (p : Bool) (h : Memory) :=
  match k.request p with
  | [] => made h
  | _ => ((made h).allocate (ArrayCallback.Dense.buffer (some 0) [k.locales p])).2

def after (k : Route) (p : Bool) (h : Memory) := fresh (canonical k p h)

theorem Live.created (a : Live k p h) :
    instanceAt (IntlConstruction.ops h) (fun _ => proto) ctor h =
      some (.normal h.nodes.length,made h) := by
  have field : (IntlConstruction.constructor k.service).own ConstructorRealm.protoKey =
      some (.data (.object proto) false false false) := by cases k <;> rfl
  have get : Get (IntlConstruction.ops h).calls h ctor ConstructorRealm.protoKey (.object ctor)
      (IntlConstruction.ops h).fuel (.normal (.object proto),h) :=
    ⟨_,(Search.own a.ctorStored field).mono
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt a.ctorStored)),.data⟩
  rw [instanceAt,ConstructorRealm.own_object get];rfl

theorem requested (k : Route) (p : Bool) (h : Memory) :
    Canonical.collectInput Setup.indexOps (made h) (k.locales p) =
      some (.normal (k.request p),canonical k p h) := by
  have us : Canonical.collect [] [ascii "en-US"] = some [ascii "en-US"] := by kernel_rfl
  have en : Canonical.collect [] [ascii "en"] = some [ascii "en"] := by kernel_rfl
  cases p
  · rfl
  · cases k with
    | big => exact Canonical.one IntlConstruction.calls Options.Range.ops us
    | number | date => exact Canonical.one IntlConstruction.calls Options.Range.ops en
    | text => rfl

structure Entered (k : Route) (p : Bool) (h : Memory) : Prop where
  origin : Live k p h
  enter : ∀ A (next : Resolve.Continue Unit A),
    Resolve.construct k.service (IntlConstruction.ops h) (fun _ => proto) ctor Setup.indexOps
      (k.locales p) .undef h next = next h.nodes.length (k.request p) .undef (canonical k p h)
  clean : Clean k.service (canonical k p h)
  missed : Get call (after k p h) (canonical k p h).nodes.length (field k.key)
    (.object (canonical k p h).nodes.length) 2 (.normal .undef,after k p h)
  retains : Live k p (after k p h)

theorem entered (a : Live k p h) : Entered k p h := by
  have clear := clean (Intrinsic.optional k) (canonical k p h)
  refine ⟨a,?_,clear,clear.misses call _,?_⟩
  · intro A next
    rw [Resolve.allocated a.created,Resolve.start,requested]
    cases k <;> rfl
  · apply Live.later
    unfold canonical
    split
    · exact a.later _
    · exact (a.later _).later _

end JsProof.Test262.IntlIntrinsic
