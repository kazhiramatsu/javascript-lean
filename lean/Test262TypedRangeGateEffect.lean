import Test262TypedRangeGateRead

/-!
Receivers of valueOf, error constructors and the allocated object
are distinguished. Only the first exceptional conversion can contribute
events. No storage operation can start after this completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

abbrev Event := ObjectId × V × List V
abbrev Memory := Heap (List Event)

def methods (fn : ObjectId) : Object :=
  ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object fn))

def start : Memory :=
  ⟨[{}, {}, {}, methods 1, methods 2, {}, {}],[]⟩

def raised (h : Memory) (fn : ObjectId) (self : V) (args : List V) :=
  let data : Object := {prototype:=some (if fn = 1 then 5 else 6)}
  ({h with extra:=(fn,self,args)::h.extra} : Memory).allocate data

def call : Calls (List Event) := fun fn self args h =>
  let (id,t) := raised h fn self args
  (.throwValue (.object id),t)

def coercion : Conversion.Operations (List Event) where
  get h i k := get call h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 1 ∨ v = .object 2)
  call h v self args := do
    let .object i := v | none
    return call i self args h

def expected (test : Bool) : Outcome (List Event) Plan :=
  if test then
    let (id,t) := raised start 1 (.object primary) []
    (.throwValue (.object id),t)
  else (.typeError,start)

def accepts (test : Bool) : Option (Outcome (List Event) Plan) → Bool
  | some (.typeError,h) => !test && decide (h = start)
  | some (.throwValue v,h) =>
    let (id,t) := raised start 1 (.object primary) []
    test && decide (v = .object id ∧ h = t)
  | _ => false

theorem exact_error {test : Bool} {out : Option (Outcome (List Event) Plan)}
    (ok : accepts test out = true) : out = some (expected test) := by
  cases out with
  | none => cases ok
  | some pair =>
    obtain ⟨answer,h⟩ := pair
    cases answer with
    | normal => cases ok
    | typeError =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have eq := of_decide_eq_true b
      cases test with
      | true => cases a
      | false => cases eq;rfl
    | throwValue v =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true b
      cases test with
      | true => rfl
      | false => cases a

theorem no_plan {q : Request} {ops : Ops (List Event)} {test : Bool}
    (done : Runs ops start q (expected test)) (plan : Plan) (h : Memory) :
    ¬ Runs ops start q (.normal plan,h) := by
  intro also
  have eq := Option.some.inj ((TypedArrays.Ranges.runs_iff.mpr done).symm.trans
      (TypedArrays.Ranges.runs_iff.mpr also))
  cases test <;> cases eq

theorem distinct_throw :
    TypedPrimitive.raw coercion Symbols.Constant.toPrimitive.id start (.object later) =
      some (.throwValue (.object 7),(raised start 2 (.object later) []).2) ∧
    (raised start 2 (.object later) []).2 ≠ (expected true).2 :=
  ⟨rfl,fun same => by cases same⟩
end JsProof.Test262.TypedRangeGate
