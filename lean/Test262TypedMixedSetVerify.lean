import Test262TypedMixedSetProbe

/-!
An observation is accepted only after both the byte-level transfer and
the appropriate expectation have been obtained. Compare the entire
column including signed zero, rather than a prefix or the return alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSetSameResize (OwnWrite)
open TypedSetTables (recode ops active)
open TypedArrays.Transfer (Runs remote typed_success)


def project (p : Input) (e : Element) (le : Bool) : Option Column := do
  guard (nonNaN p e le)
  let t ← after p e le
  reads e le t 0 p.sample.length

def check (p : Program) (e : Element) (le : Bool) :=
  permitted p.input e && match project p.input e le, p.tables.observe e le with
    | some xs,some ys => decide (xs = ys)
    | _,_ => false

def ready (p : Program) :=
  candidate p.input && unique p.tables.little && unique p.tables.big

def verify (p : Program) := ready p &&
  (Family.numeric.elements true).all fun e => check p e true && check p e false

structure Completed (p : Program) (e : Element) (le : Bool) (f : Factory) : Prop where
  initial : Initialized .factory p.input.sample e f le (bytesOf p.input e le)
  alias : Aliased p.input e f
  write : Assigned p.input e le
  lookup : ∀ cap, TypedSetGate.Lookup (TypedStaticStore.layout p.input.sample.length e f) cap
  scalar : nonNaN p.input e le = true
  result : ∃ t expected, Result p.input e le f t ∧
    p.tables.observe e le = some expected ∧
    (target p.input e f).length = some expected.length ∧
    TypedSpan.Indexed (target p.input e f) le t expected

variable {p : Program} {e : Element} {le : Bool} {f : Factory} {flags : Features}

theorem completed (ok : candidate p.input = true) (numeric : Family.numeric.contains e = true)
    (selected : f ∈ Policy.mutable.visits flags) (good : check p e le = true) :
    Completed p e le f := by
  rw [check,Bool.and_eq_true] at good
  obtain ⟨cells,agree⟩ := good
  have pair := aliases ok numeric f
  have exacts := (Bool.and_eq_true_iff.mp cells).1
  cases got : project p.input e le with
  | none => rw [got] at agree;cases agree
  | some xs =>
    cases expected : p.tables.observe e le with
    | none => rw [got,expected] at agree;cases agree
    | some ys =>
      rw [got,expected] at agree
      have eq : xs = ys := of_decide_eq_true agree
      cases eq
      obtain ⟨_,clean,run⟩ := unpack got
      obtain ⟨last,success,observed⟩ := unpack run
      refine ⟨prepared ok exacts selected le,pair,assigned pair cells le,
        fun _ => TypedSetGate.lookup _ _,guarded clean,last,xs,ran ok pair success,expected,?_⟩
      obtain ⟨size,read⟩ := read_all observed p.input.sample.length f
      have view : (target p.input e f).length = some xs.length :=
        pair.views.target.size.trans (congrArg some size.symm)
      have bound : xs.length ≤ 10 := by
        rw [candidate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
        rw [size,ok.1.2.1];decide
      refine ⟨view,TypedSpan.indexed view bound ?_⟩
      intro i x cell
      have actual := read i x cell
      rw [Nat.zero_add] at actual
      exact actual
end JsProof.Test262.TypedMixedSet
