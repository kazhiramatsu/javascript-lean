import FlowKeyedGroupInput
import FlowClassHeritageBuild

/-!
Allocate one fresh array per group in first-key order. Object entries
are fresh own data properties on a null-prototype object. The Map path
builds an ordered table instead and commits it to the allocated map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


variable {i : ObjectId} {base last : World} {rows : Keyed.Table}

def place (i : ObjectId) (k v : V) : Mode → Code World Unit
  | .collection => .done ()
  | .property => fetch (keyOf k) fun q => ClassBuild.BuildFlow.define i q (.fresh v)

theorem place_eq (i : ObjectId) (k v : V) (m : Mode) (base : World) :
    store (place i k v m) base = KeyedGroup.place base i m k v := by
  cases m with
  | collection => rfl
  | property =>
    rw [place,KeyedGroup.place]
    apply store_lookup
    intro q
    rw [store,ClassBuild.BuildFlow.define_effect]
    cases ClassBuild.define base i q (.fresh v) <;> rfl

theorem place_complete (ok : Placed base i m k v last) :
    KeyedGroup.place base i m k v = some last := by
  cases m with
  | collection => exact congrArg some (Eq.symm ok)
  | property =>
    obtain ⟨_,hit,done⟩ := ok
    exact repack hit (ClassBuild.define_iff.mpr done)

def fill (i : ObjectId) (m : Mode) : Rows → Code World Keyed.Table
  | [] => .done []
  | g::rest =>
    (array g.members).bind fun v =>
    (place i g.key v m).bind fun _ =>
    (fill i m rest).bind fun tail => .done (some ⟨g.key,v⟩::tail)

theorem fill_eq (i : ObjectId) (m : Mode) (gs : Rows) (base : World) :
    effect (fill i m gs) base = KeyedGroup.fill i m base gs := by
  induction gs generalizing base with
  | nil => rfl
  | cons g rest ih =>
    rw [fill,Flow.Linear.sequence,array_eq,KeyedGroup.fill]
    apply continue_eq
    rintro ⟨v,t⟩
    rw [resume,place_eq]
    apply continue_eq
    intro u
    rw [Flow.Linear.sequence,ih];rfl

theorem fill_iff :
    Trace (fill i m gs) base rows last ↔ Filled i m base gs rows last := by
  rw [Trace,trace_iff,fill_eq]
  refine ⟨filled,?_⟩
  intro done
  induction done with
  | nil => rfl
  | cons made put _ ih =>
    exact repack made (repack (place_complete put) (repack ih rfl))

def create : Mode → KeyedTableComposition.Plan V
  | .collection => KeyedTableComposition.constructPlan (.direct .map) .omit
  | .property => KeyedTableComposition.allocateObject {}

theorem create_eq (m : Mode) (s : KeyedTable.State) :
    effect (create m) s = KeyedGroup.create s m := by
  cases m with
  | collection => exact KeyedTableComposition.construct_eq ..
  | property => rfl

theorem create_complete {s z : KeyedTable.State} (ok : Created s m i z) :
    KeyedGroup.create s m = some (.object i,z) := by
  cases m with
  | collection => exact KeyedTable.construct_iff.mpr ok
  | property => exact congrArg some ok

def materialize (m : Mode) (h : Memory) (gs : Rows) : Query.Op Output :=
  (isolate {heap := KeyedGroup.project h} (create m)).bind fun
    | (.object i,s) => (isolate s.heap (fill i m gs)).bind fun (entries,t) =>
        .done ⟨i,populated {s with heap := t} i entries m⟩
    | _ => .blocked "invalid group result object"

theorem materialize_eq (m : Mode) (h : Memory) (gs : Rows) :
    Query.eval (materialize m h gs) = KeyedGroup.materialize m h gs := by
  rw [materialize,Query.bind,Query.run,create_eq,KeyedGroup.materialize]
  apply continue_eq
  rintro ⟨value,s⟩
  cases value with
  | object =>
    dsimp only
    rw [Query.bind,Query.run,fill_eq];rfl
  | _ => rfl

theorem materialize_iff :
    Query.eval (materialize m h gs) = some o ↔ Produced m h gs o := by
  rw [materialize_eq]
  refine ⟨produced,?_⟩
  rintro ⟨i,s,xs,t,built,done,rfl⟩
  have rows := trace_iff.mp (fill_iff.mpr done)
  rw [fill_eq] at rows
  exact repack (create_complete built) (repack rows rfl)

end JsProof.Test262.KeyedGroupComposition
