import FlowKeyedGroupKeys
import FlowClassLineage

/-!
An items assertion reads the indicated group, the actual array
length, and each indexed value in order. Object and Map size use
their own respective lookup paths.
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


open KeyedTableComposition (expect expect_eq)

def test (b : Bool) : Query.Op Unit := insist b (.done ())

theorem test_eq (b : Bool) : Query.eval (test b) = guard b := by cases b <;> rfl

theorem passed {P : Prop} [Decidable P] (p : P) : (guard (decide P) : Option Unit) = some () := by
  rw [decide_eq_true p];rfl

def compare (o : Output) (m : Mode) (k : V) (vs : List V) : Query.Op Unit :=
  (members o k m).bind fun
    | .object a =>
      (expect o.env.heap a Assign.lengthKey (num vs.length)).bind fun _ =>
      (KeyedTableComposition.readAll o.env.heap a 0 vs.length).bind fun actual =>
        test (decide (actual = vs))
    | _ => .blocked "missing group"

theorem compare_eq (o : Output) (m : Mode) (k : V) (vs : List V) :
    Query.eval (compare o m k vs) = KeyedGroup.compare o m k vs := by
  rw [compare,Query.bind,members_eq,KeyedGroup.compare]
  apply continue_eq
  intro a
  cases a with
  | object =>
    dsimp only
    rw [Query.bind,expect_eq]
    apply continue_eq;intro _
    rw [Query.bind,KeyedTableComposition.readAll_eq]
    exact continue_eq fun _ => test_eq _
  | _ => rfl

theorem compare_iff :
    Query.eval (compare o m k vs) = some () ↔ Compared o m k vs := by
  rw [compare_eq]
  refine ⟨compare_sound,?_⟩
  rintro ⟨a,read,len,seq⟩
  have got := members_iff.mpr read
  rw [members_eq] at got
  exact repack got (repack (KeyedTable.verify_iff.mpr len)
    (repack (KeyedTable.stream_iff.mpr seq) (passed rfl)))

def size (o : Output) (d : Datum) : Mode → Query.Op Unit
  | .collection => (invokeMap o .size []).bind fun v => test (decide (v = Value.primitive d))
  | .property => (keys o .property).bind fun vs => test (decide (num vs.length = Value.primitive d))

theorem size_eq (o : Output) (d : Datum) (m : Mode) :
    Query.eval (size o d m) = testSize o d m := by
  cases m with
  | collection =>
    rw [size,Query.bind,invokeMap_eq,testSize]
    exact continue_eq fun _ => test_eq _
  | property =>
    rw [size,Query.bind,keys_eq,testSize]
    exact continue_eq fun _ => test_eq _

theorem size_iff {d : Datum} :
    Query.eval (size o d m) = some () ↔ SizeIs o d m := by
  rw [size_eq]
  refine ⟨size_sound,?_⟩
  intro ok
  cases m with
  | property =>
    obtain ⟨_,did,eq⟩ := ok
    have got := keys_iff.mpr did
    rw [keys_eq] at got
    exact repack got (passed eq)
  | collection =>
    have got := invokeMap_iff.mpr ok
    rw [invokeMap_eq] at got
    exact repack got (passed rfl)

def inspect (m : Mode) (r : Registers) (o : Output) : Check → Query.Op Unit
  | .calls _ | .closes _ => .blocked "expected counter check"
  | .size d => size o d m
  | .distinct => test (decide (r.input ≠ Value.object o.id))
  | .instance d =>
    (KeyedTableComposition.instancePlan (localMap o) "map" .map).bind fun b =>
      test (decide (flag b = Value.primitive d))
  | .prototype d =>
    (isolate o.env.heap (Flow.PrototypeGraph.direct o.id)).bind fun
      | (.normal v,_) => test (decide (v = Value.primitive d))
      | _ => .blocked "abrupt prototype access"
  | .inherited d => expect o.env.heap o.id (key "hasOwnProperty") (.primitive d)
  | .keys es => (values r.ref es).bind fun vs =>
    (keys o m).bind fun actual => test (decide (actual = vs))
  | .items e es => fetch (KeyedGroup.eval r.ref e) fun k =>
    (values r.ref es).bind fun vs => compare o m k vs

theorem inspect_eq (m : Mode) (r : Registers) (o : Output) (c : Check) :
    Query.eval (inspect m r o c) = KeyedGroup.inspect m r o c := by
  cases c with
  | calls | closes => rfl
  | size => exact size_eq ..
  | distinct => exact test_eq _
  | «instance» =>
    rw [inspect,Query.bind,KeyedTableComposition.instance_eq,KeyedGroup.inspect]
    exact continue_eq fun _ => test_eq _
  | prototype =>
    rw [inspect,Query.bind,Query.run,Flow.PrototypeGraph.direct_effect,KeyedGroup.inspect]
    apply continue_eq;rintro ⟨result,_⟩
    cases result with
    | normal => exact test_eq _
    | _ => rfl
  | inherited => exact expect_eq ..
  | keys =>
    rw [inspect,Query.bind,values_eq,KeyedGroup.inspect]
    apply continue_eq;intro _
    rw [Query.bind,keys_eq]
    exact continue_eq fun _ => test_eq _
  | items =>
    rw [inspect,Query.lookup,KeyedGroup.inspect]
    apply continue_eq;intro _
    rw [Query.bind,values_eq]
    exact continue_eq fun _ => compare_eq ..

end JsProof.Test262.KeyedGroupComposition
