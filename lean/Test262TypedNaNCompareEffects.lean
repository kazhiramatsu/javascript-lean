import Test262TypedNaNCompareMemory
import Test262TypedArrayWriteDefine
import Test262TypedArrayWriteSet
import Test262TypedRangeRealm

/-!
Attach the canonical representative of each single-lane write to
both exotic routes. The conversion, validity checks and presence of
the value field determine whether the byte write happens. The
observation proof then varies that word over all admissible encodings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open TypedArraySetup (factories)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes Update)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column Cases visits nan_at)
open TypedArrayWrite (fromView fromHeap)
open DataViews.Overlay (applyTo)
open TypedArrays.Ranges (Runs runs_iff)
open TypedArrayStates (firstId secondId bufferId)

def descriptor : Objects.Properties.Fields := {value := some (.primitive nan)}

def SetZero (w : Witness) (le : Bool) (before after : Bytes) :=
  let a := Snapshot.mk w le before
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (call : Calls S) (h : Heap S),
    TypedArrayWrite.setIndexed hook call (fromView a) (fromHeap a h) (Assign.indexKey 0)
      (.primitive nan) (.object w.id) =
      some (.normal true,fromHeap ⟨w,le,after⟩ h)

def DefineZero (w : Witness) (le : Bool) (before after : Bytes) :=
  let a := Snapshot.mk w le before
  descriptor.valid = true ∧
  TypedArrayWrite.orThrow w.id (.normal true) = .normal (.object w.id) ∧
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (h : Heap S),
    TypedArrayWrite.defineIndexed hook (fromView a) (fromHeap a h) (key "0") descriptor =
      some (.normal true,fromHeap ⟨w,le,after⟩ h)

variable {w : Witness} {m : Method} {e : Element} {f : Factory} {le : Bool}
  {log : History}

theorem indexed (size : w.length = some 1)
    (write : Writes w le 0 [nan] [nan] [] log) (before : Bytes) :
    SetZero w le before (applyTo before Update.word log) ∧
    DefineZero w le before (applyTo before Update.word log) := by
  have k := TypedSearch.key_proof (i:=0) (by decide)
  have valid := k.valid w _ size (by decide)
  let a := Snapshot.mk w le before
  have common : ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (h : Heap S),
      TypedArrayWrite.ElementWrite hook (fromView a) (fromHeap a h) (.ofNat 0)
        (.primitive nan) (.normal true,fromHeap ⟨w,le,applyTo before Update.word log⟩ h) := by
    intro S hook h
    cases write with
    | cons convert encoded _ tail =>
      cases tail
      exact .done (.scalar rfl convert) (.hit valid encoded)
  refine ⟨fun _ hook _ h => TypedArrayWrite.indexed_iff.mpr
    ⟨_,k.canonical,.same rfl (common _ hook h)⟩,rfl,rfl,?_⟩
  exact fun _ hook h => TypedArrayWrite.define_iff.mpr
    ⟨_,k.canonical,.value valid (TypedArrayWrite.eligible_iff.mp rfl) rfl (common _ hook h)⟩

def Fill (e : Element) (f : Factory) :=
  let w := record 3 e f
  TypedRange.Lookup "fill" TypedRange.filler (layout 3 e f) w.capacity ∧
    Runs (TypedRange.operations (fun _ => w.length) TypedRange.ordinary false) TypedRange.start
      (.fill (.primitive nan) .undef .undef) (.normal (.fill nan 0 3),TypedRange.start)

theorem filled (e : Element) (f : Factory) : Fill e f := by
  refine ⟨TypedRange.fill_lookup _ _,?_⟩
  rw [TypedStaticStore.length (by decide)]
  apply runs_iff.mp
  kernel_rfl

def Action (m : Method) (e : Element) (f : Factory) (le : Bool) (log : History) : Prop :=
  match m with
  | .fill => Fill e f
  | .assign => ∀ before, SetZero (record 1 e f) le before (applyTo before Update.word log)
  | .define => ∀ before, DefineZero (record 1 e f) le before (applyTo before Update.word log)

def sample (m : Method) (e : Element) (f : Factory) := record m.width e f

def Stores (m : Method) (e : Element) (f : Factory) (le : Bool) (log : History) :=
  Writes (sample m e f) le 0 (column m.width) (column m.width) [] log

theorem stored (is : Float e) (m : Method) (f : Factory) (le : Bool) :
    ∃ log, Stores m e f le log ∧ Action m e f le log := by
  have normalized : Normalized (sample m e f).view.element (column m.width) (column m.width) :=
    is.normalized _
  obtain ⟨log,write⟩ := TypedColumn.Normalized.written (w:=sample m e f) normalized le 0 []
  refine ⟨_,write,?_⟩
  cases m with
  | fill => exact filled e f
  | assign =>
    exact fun before => (indexed (TypedStaticStore.length (by decide) e f) write before).1
  | define =>
    exact fun before => (indexed (TypedStaticStore.length (by decide) e f) write before).2
end JsProof.Test262.TypedNaNCompare
