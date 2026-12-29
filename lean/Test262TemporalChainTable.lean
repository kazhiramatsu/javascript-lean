import Test262TemporalChainRun
import ObjectEnumeratePair
import ObjectArrayDenseForEach

/-!
An Object.entries input is a fresh object with one or two ordinary
non-index keys. The only observable identity of each already constructed
bag is the reference stored in its corresponding entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

open Enumerate (create ordinary item entryEvents twoEvents Enumerates)
open ArrayCallback.Dense (buffer)
open Values (Text)

def firstKey := ascii "year2000"
def lastKey := ascii "year1"

def table (r : Host) (a : ObjectId) (b : Option ObjectId) :=
  let left := ({prototype := some r.objectProto} : Object).put (.string firstKey) (.fresh (.object a))
  match b with
  | none => left
  | some j => left.put (.string lastKey) (.fresh (.object j))

def factory (r : Host) : Arrays.Factory S := ⟨some r.arrayProto,fun _ s => s⟩

def dense (r : Host) (xs : List V) := buffer (some r.arrayProto) xs

def ArrayAt (r : Host) (w : World S) (i : ObjectId) (xs : List V) :=
  w.heap.node i = some (dense r xs)

variable {S : Type} {w t : World S} {r : Host} {a i j : ObjectId} {vs : List V}

theorem ArrayAt.keep (seen : ArrayAt r w a vs) (ex : w.extendsHeap t) :
    ArrayAt r t a vs := (ex.2 _ _ seen).1

theorem two (r : Host) (w : World S) (x y : V) :
    ∃ i t, create (factory r) w.heap [x,y] = some (i,t.heap) ∧
      ArrayAt r t i [x,y] ∧ w.extendsHeap t := by
  let o := dense r [x,y]
  exact ⟨_,w.push o none,rfl,w.heap.node_allocate o,w.push_preserves o none⟩

theorem one (r : Host) (w : World S) (x : V) :
    ∃ i t, create (factory r) w.heap [x] = some (i,t.heap) ∧
      ArrayAt r t i [x] ∧ w.extendsHeap t := by
  let o := dense r [x]
  exact ⟨_,w.push o none,rfl,w.heap.node_allocate o,w.push_preserves o none⟩

def singleEvents (i x j a : ObjectId) : List Enumerate.Event :=
  [.effect (.keys i (.normal [.string firstKey]))] ++
    entryEvents i x firstKey (.object a) ++ [.array [.object x] j]

theorem single {x : ObjectId} {u : World S} (call : Objects.Calls S)
    (node : w.heap.node i = some (table r a none))
    (pair : create (factory r) w.heap (item firstKey (.object a)) = some (x,u.heap))
    (outer : create (factory r) u.heap [.object x] = some (j,t.heap)) :
    Enumerates (ordinary (factory r) call Assign.noBox) w.heap (.enumerable .entries)
      (.object i) ⟨.normal j,t.heap,singleEvents i x j a⟩ := by
  have keys : (table r a none).ownKeys = [.string firstKey] := by rfl
  have hit : (table r a none).own (.string firstKey) = some (.fresh (.object a)) := Object.own_put ..
  apply Enumerate.run_iff.mp
  rw [Enumerate.snapshot (ops := ordinary (factory r) call Assign.noBox) (Assign.ordinary_keys node call Assign.noBox),
    keys,Enumerate.fromKeys,Enumerate.entry call node hit pair,Enumerate.walk]
  dsimp only
  rw [show [Objects.Value.object x].reverse = [.object x] by rfl,Enumerate.runPhase]
  change create (ordinary (factory r) call Assign.noBox).factory u.heap [.object x] = _ at outer
  rw [outer]
  rfl

end JsProof.Test262.TemporalChain
