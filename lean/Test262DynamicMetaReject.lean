import Test262DynamicMetaPrimitive
import Test262DynamicErroredError
import Test262DynamicNativePromise

/-!
Default HostGetImportMetaProperties and HostFinalizeImportMeta. Allocate metadata once, settle a fresh import promise with the newly created TypeError and retain both the cached metadata and the exception object. A synchronous failure during conversion becomes an asynchronous rejection without a host module request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMeta
open DynamicActive.Intrinsic (key ascii read noGetter conversion)
open ModuleMeta (cached ensure)
open Objects (Object Key)
open Objects.Assign (bind_some_iff)

def typeCtor : Object := {prototype := some 9,properties := [
  (key "name",.data (.primitive (.text (ascii "TypeError"))) false false true),
  (key "prototype",.data (.object 12) false false false)]}

def typeProto : Object := {prototype := some 10,properties := [
  (key "name",.data (.primitive (.text (ascii "TypeError"))) true false true),
  (key "message",.data (.primitive (.text [])) true false true),
  (key "constructor",.data (.object 11) true false true)]}

-- The first thirteen addresses represent ordinary realm intrinsics.
-- Default host hooks allocate metadata at 13. The failed conversion
-- subsequently constructs its TypeError at 14.
def initial : ModuleMeta.State :=
  {heap := ⟨DynamicErrored.initial.nodes ++ [typeCtor,typeProto],()⟩}

def fresh (owner : String) := (ensure initial owner).2

def failed (owner : String) : ModuleMeta.State :=
  let store := fresh owner
  {store with heap := (store.heap.allocate {prototype := some 12}).2}

inductive Reaction where
  | recover | notify
  deriving Repr, DecidableEq

abbrev Pool := Async.State Reaction

structure Pending where
  store : ModuleMeta.State
  tasks : Pool
  deriving Repr

def failure (id : Nat) : Async.Outcome := .rejected (.object id)

-- Only a verified abrupt conversion takes this route. A successful
-- conversion would enter the host, and is outside this profile.
def issue (owner : String) : Option Pending := do
  let (id,store) := ensure initial owner
  let pool := ({} : Pool).alloc
  let (.typeError,h) ←
    Objects.Conversion.Exotic.run conversion 0 store.heap (some .string) (.object id) | none
  let (.normal (.object proto),t) ← read h 11 (key "prototype") | none
  let (err,u) := t.allocate {prototype := some proto}
  let jobs ← pool.settle 0 (failure err)
  pure ⟨{store with heap := u},jobs⟩

def rejected : Pool :=
  {fresh := 1,table := [(0,.settled (failure 14)),(0,.pending [])],unhandled := [0]}

def pending (owner : String) : Pending := ⟨failed owner,rejected⟩

structure Created (owner : String) : Prop where
  freshBefore : initial.heap.node 13 = none
  materialized : ensure initial owner = (13,fresh owner)
  freshObject : (fresh owner).heap.node 13 = some {}
  noMethods : missing (fresh owner).heap 13 = some true
  abstractFailure : Objects.Conversion.Exotic.Converts conversion 0 (fresh owner).heap
    (some .string) (.object 13) (.typeError,(fresh owner).heap)
  beforeError : (fresh owner).heap.node 14 = none
  afterError : (failed owner).heap.node 14 = some {prototype := some 12}
  inherited : Objects.Get noGetter (failed owner).heap 14 (key "constructor") (.object 14) 4
    (.normal (.object 11),(failed owner).heap)
  stable : (failed owner).heap.node 13 = some {}
  saved : cached owner (failed owner).metadata = some 13
  reuse : ensure (failed owner) owner = (13,failed owner)
  reply : issue owner = some (pending owner)
  settled : rejected.lookup 0 = some (.settled (failure 14))
  transient : rejected.queue = [] ∧ rejected.unhandled = [0]
  intrinsic : DynamicNativePromise.Observed rejected 0

theorem created (owner : String) : Created owner := by
  have saved : cached owner (failed owner).metadata = some 13 := ModuleMeta.save initial owner
  have node : (fresh owner).heap.node 13 = some {} := rfl
  exact ⟨rfl,rfl,node,rfl,cannot_convert node rfl rfl conversion rfl rfl,rfl,rfl,
    Objects.get_iff.mpr rfl,rfl,saved,ModuleMeta.reuse saved,rfl,rfl,⟨rfl,rfl⟩,
    DynamicNativePromise.available (p := .settled (failure 14)) rfl⟩

-- Each syntactic import.meta in the condition goes through the
-- metadata cache. Test the own keys in source order.
def absentAt (s : ModuleMeta.State) (owner : String) (k : Key) : Option Bool :=
  let (id,store) := ensure s owner
  noOwn store.heap id k

def condition (s : ModuleMeta.State) (owner : String) : Option Bool := do
  if !(← absentAt s owner Objects.Conversion.toStringKey) then return false
  if !(← absentAt s owner Objects.Conversion.valueOfKey) then return false
  absentAt s owner (.symbol 0)

theorem cache_hits (s : ModuleMeta.State) (owner : String) {id}
    (hit : cached owner s.metadata = some id) (k : Key) :
    absentAt s owner k = noOwn s.heap id k := by
  unfold absentAt; rw [ModuleMeta.reuse hit]

theorem selected (owner : String) : condition (failed owner) owner = some true := by
  unfold condition
  have eq := cache_hits (failed owner) owner (created owner).saved
  exact bind_some_iff.mpr ⟨true,eq Objects.Conversion.toStringKey,
    bind_some_iff.mpr ⟨true,eq Objects.Conversion.valueOfKey,eq (.symbol 0)⟩⟩

end JsProof.Test262.DynamicMeta
