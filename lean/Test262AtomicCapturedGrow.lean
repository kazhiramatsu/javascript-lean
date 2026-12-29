import Test262AtomicCell
import Test262TypedArrayResizeBytes

/-!
The single-agent default growth path has a successful sequentially consistent compare-and-exchange on the first attempt. The bound is four bytes and allocation succeeds. The payload is disjoint from the byte length block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCaptured
open Objects.TypedArrays (Element Fixed Witness Capacity)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)
open TypedArraySetup (Extent)
open AtomicCell (Step Call Log)

/-- A SharedArrayBuffer's byte length is in a separate eight-byte
block. Its bytes can use either order. The ordinary payload reserves
four zero bytes from allocation onward. -/
def counter (id : Objects.ObjectId) (little : Bool) : Span := ⟨id,0,8,little⟩

def sampleLength : Call := ⟨.read true,.same (.big 0)⟩

def changeLength : Call := ⟨.compare (.big 0) (.big 4),.same (.big 0)⟩

def schedule := [sampleLength,changeLength]

def growth : Log :=
  ⟨[⟨sampleLength,0,⟨.read,0,0⟩⟩,⟨changeLength,0,⟨.modify,0,4⟩⟩],4⟩

theorem compared : AtomicCell.Executes .bigUint64 schedule 0 growth :=
  AtomicCell.execute_iff.mp rfl

def publish (id : Objects.ObjectId) (little : Bool) (h : Bytes) :=
  AtomicCell.commit (counter id little) growth.records h

structure Published (id : Objects.ObjectId) (little : Bool) (h : Bytes) : Prop where
  separate : id ≠ bufferId
  first : (counter id little).read h = 0
  serial : AtomicCell.Serial .bigUint64 (counter id little) growth.records h (publish id little h)
  length : (counter id little).read (publish id little h) = 4
  events : AtomicCell.events true .bigUint64 (counter id little) growth.records =
    [⟨.seqCst,true,counter id little,some 0,none⟩,
     ⟨.seqCst,true,counter id little,some 0,some 4⟩]

theorem published {id : Objects.ObjectId} (fresh : id ≠ bufferId) (old : (counter id little).read h = 0) :
    Published id little h := by
  obtain ⟨serial,last⟩ := compared.realized (a := counter id little) rfl old
  exact ⟨fresh,old,serial,last,rfl⟩

theorem Published.frame {id : Objects.ObjectId} (ok : Published id little h) (start width : Nat)
    (order : Bool) :
    (Span.mk bufferId start width order).read (publish id little h) =
      (Span.mk bufferId start width order).read h :=
  ok.serial.frame (.inl ok.separate)

theorem Published.fresh_zero {id : Objects.ObjectId} (ok : Published id little zeros)
    (order : Bool) :
    (Span.mk bufferId 0 4 order).read (publish id little zeros) = 0 := by
  rw [ok.frame]
  exact Objects.DataViews.pack_zero (fun _ => rfl) _ _ _

theorem allocation (little : Bool) : ∃ id, Published id little zeros := by
  refine ⟨bufferId+1,published (Nat.succ_ne_self _) ?_⟩
  exact Objects.DataViews.pack_zero (fun _ => rfl) _ _ _

end JsProof.Test262.AtomicCaptured
