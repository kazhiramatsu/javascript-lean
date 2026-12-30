import Test262RegExpSymbolSplitClone
import Test262JSONWriteHeap
import ObjectJSONSetupMachine

/-! SerializeJSONProperty on a projected array of primitives. Each
property comes from the current heap. Array dispatch is tied to the
allocation in @@split and no replacer, spacing or toJSON hook is used. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpSymbolSplit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open RegExpSymbolCall (Header binding prepare Prepared prepared encodePath)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpModifier (Source createRx entered Entered)
open RegExpContext (Literal)
open RegExpTemplate (text)
open RegExpArrayResult (Classified)

def brands (j : ObjectId) : Arrays.Brands State where
  array := fun _ i => i == j
  proxy := fun _ _ => .ordinary

theorem branded {h t : World} (born : Classified 1 j h) (live : t.node j = some obj) :
    ∃ base : World, j = base.nodes.length ∧ brands j = RegExpArrayResult.tracked base ∧
      Arrays.isArray (brands j) t (.object j) = some (.normal true,t) := by
  obtain ⟨u,_,_,_,_,alloc,_,_⟩ := born
  have atEnd : j = u.nodes.length := (congrArg Prod.fst alloc).symm
  subst j
  refine ⟨u,rfl,rfl,?_⟩
  have ordinary : (brands u.nodes.length).Ordered t := by
    intro _ _ _ _ _ _ impossible
    cases impossible
  apply (Arrays.isArray_iff ordinary).mpr
  exact ⟨.array live (Nat.beq_refl _),rfl⟩

def getV (s : World) (v : Objects.Value) (k : Text) : Option (Outcome State Objects.Value) := do
  let (.normal value,t) ← (JSONWriteHeap.read s v k : Option (Outcome State Objects.Value)) | none
  if k = JSONWrite.field ∧ value ≠ .undef then none else some (.normal value,t)

theorem gets (hit : getV h (.object i) k = some out) :
    Get JSONReviver.noGetters h i (.string k) (.object i) h.nodes.length out := by
  obtain ⟨actual,read,tail⟩ := Assign.bind_some_iff.mp hit
  have got := get_iff.mpr read
  split at tail
  next _ _ eq =>
    cases eq
    split at tail
    next => cases tail
    next => cases tail;exact got
  next => cases tail

def writer (j : ObjectId) : JSONWrite.Ops State where
  getV := getV
  callable _ := false
  call _ _ _ _ := none
  unbox h i := if i = j then some (.normal (.value (.object j)),h) else none
  isArray h i := if i = j then Arrays.isArray (brands j) h (.object j) else none
  length := JSONReviver.arrayLength
  keys _ _ := none
  number _ := none

def settings (j : ObjectId) : JSONSetup.Ops State where
  writer := writer j
  boxedKey _ _ := none
  boxedSpace _ _ := none

def emit (j : ObjectId) (h : World) (expected : Text) : Option World := do
  let _ ← h.node j
  let (.normal (some s),t) ← JSONSetup.run (settings j) 2 0 h (.object j) .undef .undef | none
  if Harness.same (.text s) (.text expected) then some t else none

def Emitted (j : ObjectId) (h : World) (expected : Text) (t : World) :=
  ∃ base : World, j = base.nodes.length ∧ brands j = RegExpArrayResult.tracked base ∧
    Arrays.isArray (brands j) h (.object j) = some (.normal true,h) ∧
    ∃ s, JSONSetup.Run (settings j) 2 0 h (.object j) .undef .undef (.normal (some s),t) ∧
      Harness.same (.text s) (.text expected) = true

theorem emitted {u : World} (origin : Classified 1 j u) (ok : emit j h expected = some t) :
    Emitted j h expected t := by
  obtain ⟨_,live,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,encode,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next _ _ eq =>
    cases eq
    split at last
    next valid =>
      cases last
      obtain ⟨base,pos,tag,arr⟩ := branded origin live
      exact ⟨base,pos,tag,arr,_,JSONSetup.run_iff.mp encode,valid⟩
    next => cases last
  next => cases last

end JsProof.Test262.RegExpSymbolSplit
