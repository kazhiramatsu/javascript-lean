import Test262TypedWindowDiffRead

/-!
The ordinary default hint tries valueOf first. The inherited Array
toString then selects the callable typed join with no arguments. Use
the actual snapshot as the source of the typed join.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiff
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Row Observed output post rebase Roster roster)
open TypedArrayInstances (Getter)
open TypedArrayStates (target)
open TypedArrayFamily (projection address)
open TypedWindow (Event Memory)
open TypedArrays.Join (Joined)
open TypedWindowSizes (Length layout)

open TypedArrayBrands (Entry resolve)
open TypedJoin (convert argument initial ops Executed)
open Conversion (toStringKey valueOfKey)

def undefinedSep : TypedJoin.Separator := .primitive .undef
def h0 := initial undefinedSep
def receiver : V := .object resultId
def string (s : Text) : V := .primitive (.text s)

def method : Entry := ⟨31,.prototype,"toString",0,.generic⟩

def StringLookup (l : Layout) :=
  let projected := projection l.kind .prototype (.named method.key)
  ∀ callbacks : Calls Unit, Get callbacks projected (address .prototype l.kind) toStringKey
    target 2 (.normal (.object method.id),projected)

theorem lookup (l : Layout) : StringLookup l := by
  have found : resolve .prototype "toString" = some method := rfl
  exact (TypedArrayStates.inherited_method found l (.live 0) []).1

/-- The three pristine inherited methods and missing exotic hook, projected
to the IDs used in TypedArrayBrands and Object.prototype.valueOf. -/
def get (h : Memory) (i : ObjectId) (k : Key) : Option (Outcome (List Event) V) :=
  if i = resultId then
    let v : V :=
      if k = valueOfKey then .object 1
      else if k = toStringKey then .object method.id
      else if k = ArrayJoin.joinKey then .object TypedJoin.method.id
      else .undef
    some (.normal v,h)
  else none

def dispatch (a : Snapshot) : ArrayJoin.Dispatch (List Event) where
  base := {TypedJoin.base a with get:=get}
  callable _ v := decide (v = .object TypedJoin.method.id)
  intrinsic := .object 2
  call h v self args :=
    if v = .object TypedJoin.method.id ∧ self = receiver ∧ args = [] then
      (TypedArrays.Join.run (ops (convert undefinedSep) a) a.record h .undef).map
        (Outcome.map string)
    else none

def coercion (a : Snapshot) : Conversion.Operations (List Event) where
  get := get
  callable _ v := decide (v = .object 1 ∨ v = .object method.id)
  call h v self args :=
    if self = receiver ∧ args = [] then
      if v = .object 1 then some (.normal self,h)
      else if v = .object method.id then ArrayJoin.stringify (dispatch a) h self
      else none
    else none

variable {a : Snapshot} {s : Text}

theorem stringify (done : Executed a undefinedSep (.normal s,h0)) :
    ArrayJoin.Stringifies (dispatch a) h0 receiver (.normal (string s),h0) := by
  refine .dispatch (i:=resultId) (t:=h0) (u:=h0) (method:=.object TypedJoin.method.id)
    rfl rfl ?_
  change (TypedArrays.Join.run _ _ _ _).map (Outcome.map string) = _
  exact congrArg (Option.map (Outcome.map string)) (TypedArrays.Join.joined_iff.mpr done)

theorem coerced (used : ArrayJoin.Stringifies (dispatch a) h0 receiver (.normal (string s),h0)) :
    Conversion.Exotic.Converts (coercion a) Symbols.Constant.toPrimitive.id
      h0 none receiver (.normal (string s),h0) := by
  refine Conversion.Exotic.FromObject.fallback (method:=.undef) (t:=h0) rfl rfl ?_
  refine Conversion.Ordinary.fallback (t:=h0) (second:=(.normal (some (string s)),h0)) ?_ ?_
  · exact Conversion.Attempts.called (v:=.object 1) (t:=h0) (out:=(.normal receiver,h0)) rfl rfl rfl
  · exact Conversion.Attempts.called (v:=.object method.id) (t:=h0)
      (out:=(.normal (string s),h0)) rfl rfl (ArrayJoin.stringify_iff.mpr used)
end JsProof.Test262.TypedWindowDiff
