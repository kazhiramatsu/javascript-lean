import FlowTypedArrayMember
import FlowTypedArrayFactoryBuild
import FlowLinearFetch
import Test262TypedCtorNewData

/-! Concrete reads for the property bag and for ordinary array literals.
An indexed callback sees its true offset, including in a suffix. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNewComposition
open TypedCtorNew
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Values (Datum)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open DataViewFlow (Trace)
open Flow (Runs)
open TypedArrayFactoryComposition (followed required)
variable {x : Source} {e src : Element} {le : Bool} {f : Factory}
  {cs : Column} {mem : Bytes} {post : Post} {a : Actual} {b : Buffer} {n : Nat}
open GeneratorMeta (key num)
open TypedCtorProto (calls)
open Objects
variable {A S : Type}

def expect (p : Prop) [Decidable p] : Code Unit Unit := require p (.done ())

theorem expect_iff {p : Prop} [Decidable p] : Trace (expect p) () () () ↔ p := by
  rw [expect,required]
  exact ⟨And.left,fun h => ⟨h,.refl⟩⟩

def executeAt [DecidableEq S] [DecidableEq A] (op : Code S A) (s : S) (a : A) (t : S) :
    Code Unit Unit := (isolate s op).bind fun actual => expect (actual = (a,t))

theorem executeAt_iff [DecidableEq S] [DecidableEq A] {op : Code S A} {s t : S} {a : A} :
    Trace (executeAt op s a t) () () () ↔ Trace op s a t := by
  rw [executeAt,Trace,Flow.VM.execution_iff,Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨pair,⟨⟩,act,check⟩
    obtain rfl := expect_iff.mp (Flow.VM.execution_iff.mpr check)
    exact (isolate_iff.mp act).1
  · exact fun act => ⟨(a,t),(),isolate_iff.mpr ⟨act,rfl⟩,
      Flow.VM.execution_iff.mp (expect_iff.mpr rfl)⟩

def property (h : World) (k : Objects.Key) (v : Objects.Value) : Code Unit Unit :=
  executeAt (TypedIntrinsic.read calls 1 k 2) h (.normal v) h

theorem property_iff {h : World} {k : Objects.Key} {v : Objects.Value} :
    Trace (property h k v) () () () ↔ Objects.Get calls h 1 k (.object 1) 2 (.normal v,h) := by
  rw [property,executeAt_iff,Trace,Flow.VM.execution_iff,TypedIntrinsic.read_iff]

def bag (x y z : Datum) : Code Unit Unit :=
  let h := recordHeap x y z
  (property h (.symbol 0) .undef).bind fun _ =>
  (property h (key "length") (num 3)).bind fun _ =>
  (property h (key "0") (.primitive x)).bind fun _ =>
  (property h (key "1") (.primitive y)).bind fun _ =>
  property h (key "2") (.primitive z)

theorem bag_iff {x y z : Datum} :
    Trace (bag x y z) () () () ↔ Record x y z := by
  rw [bag]
  dsimp only
  rw [followed,property_iff,followed,property_iff,followed,property_iff,followed,property_iff,
    property_iff]
  exact Iff.rfl

def indexed (step : Nat → Datum → Code Unit Unit) : Nat → Column → Code Unit Unit
  | _,[] => .done ()
  | i,v::vs => (step i v).bind fun _ => indexed step (i+1) vs

theorem indexed_iff {step : Nat → Datum → Code Unit Unit} :
    Trace (indexed step n cs) () () () ↔
    ∀ i value, atIndex cs i = some value → Trace (step (n+i) value) () () () := by
  induction cs generalizing n with
  | nil => exact ⟨fun _ _ _ h => (by cases h),fun _ => .refl⟩
  | cons head tail ih =>
    rw [indexed,followed,ih]
    constructor
    · rintro ⟨start,rest⟩ i v found
      cases i with
      | zero => cases found; exact start
      | succ i => rw [Nat.add_succ,← Nat.succ_add]; exact rest i v found
    · intro all
      refine ⟨all 0 head rfl,?_⟩
      intro i v found
      rw [Nat.succ_add,← Nat.add_succ]
      exact all (i+1) v found

def array (cells : Column) : Code Unit Unit :=
  fetch (Arrays.literal (some 0) (slots cells)) fun obj =>
    require (Arrays.lengthOf obj = some (cells.length,true)) <|
      indexed (fun i v => property ⟨[{},obj],()⟩ (Objects.Assign.indexKey i) (.primitive v)) 0 cells

theorem array_iff : Trace (array cs) () () () ↔ Dense cs := by
  rw [array,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨obj,lit,checks⟩
    obtain ⟨len,sequence⟩ := Flow.Linear.require_iff.mp checks
    refine ⟨obj,lit,len,?_⟩
    intro i v found
    have get := indexed_iff.mp (Flow.VM.execution_iff.mpr sequence) i v found
    rw [Nat.zero_add] at get
    exact property_iff.mp get
  · rintro ⟨obj,lit,len,entries⟩
    refine ⟨obj,lit,Flow.Linear.require_iff.mpr
      ⟨len,Flow.VM.execution_iff.mp (indexed_iff.mpr ?_)⟩⟩
    intro i v found
    rw [Nat.zero_add]
    exact property_iff.mpr (entries i v found)

end JsProof.Test262.TypedCtorNewComposition
