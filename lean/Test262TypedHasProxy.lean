import Test262TypedHasProjected

/-!
A missing string key dispatches to the newly installed proxy. GetMethod
uses the handler's ordinary data property. Calling the trap allocates a
fresh Test262Error, whose abrupt completion carries the updated heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built factories tracks)
open TypedArrayIndex (Snapshot Classified)
open Proxies
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedWindow (Roster roster)
open Assignments (ascii)

def link (_ : H) (i : ObjectId) : Link := if i = 4 then .live 2 5 else .ordinary

def method (h : H) (i : ObjectId) : Option (Outcome (List Invocation) (Option ObjectId)) := do
  let (.normal (.object fn),h) ← Objects.get (fun _ _ _ t => (.typeError,t))
    h i (key "has") (.object i) 1 | none
  guard (fn = 6)
  return (.normal (some fn),h)

def hooks : Presence.Hooks (List Invocation) where
  link := link
  method := method
  call := fun h fn this args => do
    guard (fn = 6)
    let (i,t) := h.allocate {}
    return (.throwValue (.object i),{t with extra:=⟨fn,this,args⟩::h.extra})

def attached : Object := {prototype:=some 4}
def before := start.setNode 0 attached
def args : List V := [.object 2, Presence.keyValue foo]
def after : H := {(before.allocate {}).2 with extra:=[⟨6,.object 5,args⟩]}
def installedFoo := attached.put foo (.data val false false false)
def finalHeap : H := after.setNode 0 installedFoo

theorem numeric {a : Snapshot} (ok : Valid a) {i : Nat} (small : i < 10)
    (h : H) (p : Presence.Hooks (List Invocation)) :
    run p a h (Assign.indexKey i) = some (.normal (decide (i < 1)),h) := by
  have tag := (TypedSearch.key_proof small).canonical
  rw [independent tag _ _ _ 0,TypedOwnResize.membership a h 0 small,ok.2]
  rfl

structure Trapped (a : Snapshot) : Prop where
  attachedProxy : Prototypes.attach link start 0 4 = some before
  present : run hooks a before (Assign.indexKey 0) = some (.normal true,before)
  absent : run hooks a before (Assign.indexKey 1) = some (.normal false,before)
  missing : TypedArrayIndex.inspect a before foo = some none
  lookup : Get (fun _ _ _ t => (.typeError,t)) before 5 (key "has") (.object 5) 1
    (.normal (.object 6),before)
  throws : Presence.Executed hooks before 4 foo (.throwValue (.object 8),after)
  through : run hooks a before foo = some (.throwValue (.object 8),after)
  fresh : before.node 8 = none ∧ after.node 8 = some {}
  receiver : after.extra = [⟨6,.object 5,args⟩]
  ordinary : Classified foo .ordinary
  define : Objects.Properties.Applied attached foo {value:=some val} installedFoo
  final : run hooks a finalHeap foo = some (.normal true,finalHeap)
  trace : finalHeap.extra = after.extra

theorem trapped {a : Snapshot} (ok : Valid a) : Trapped a := by
  have tag : Classified foo .ordinary := TypedArrayIndex.classified_iff.mp rfl
  have called : Presence.Executed hooks before 4 foo (.throwValue (.object 8),after) :=
    Presence.run_iff.mp rfl
  have hit : before.node a.record.id = some attached := by rw [ok.1];rfl
  refine ⟨rfl,numeric ok (i:=0) (by decide) _ _,numeric ok (i:=1) (by decide) _ _,
    TypedArrayIndex.own_iff.mpr (.ordinary (o:=attached) tag hit),get_iff.mpr rfl,called,
    (delegated tag hit rfl rfl).mpr called,⟨rfl,rfl⟩,rfl,tag,Objects.Properties.define_iff.mp rfl,
    local_hit (d:=.data val false false false) tag (o:=installedFoo) ?_ rfl,rfl⟩
  rw [ok.1]
  rfl
end JsProof.Test262.TypedHas
