import Test262TypedNaNCompareBatch

/-!
The inner counter iterates over the original sample, the outer counter
over the pinned helper. Both increments use Number arithmetic. The
next row receives the bytes left by the preceding two operations.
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
open TypedArrayFamily (address)

def precision (fa : ObjectId) : Option String :=
  if fa = address .constructor .float16 then some "half"
  else if fa = address .constructor .float32 then some "single"
  else if fa = address .constructor .float64 then some "double"
  else none

theorem selected (is : Float e) : ∃ s, precision (address .constructor e) = some s := by
  rcases is with rfl|rfl|rfl
  · exact ⟨"double",by kernel_rfl⟩
  · exact ⟨"single",by kernel_rfl⟩
  · exact ⟨"half",by kernel_rfl⟩

def checkStep (bound i : Nat) :=
  (Number.ofNat i).lt (.ofNat bound) &&
    decide (Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1)))

def loop (bound : Nat) : Nat → Nat → Bool
  | i,0 => !(Number.ofNat i).lt (.ofNat bound)
  | i,n+1 => checkStep bound i && loop bound (i+1) n

inductive Counts (bound : Nat) : Nat → Prop where
  | done : i = bound → (Number.ofNat i).lt (.ofNat bound) = false → Counts bound i
  | go : i < bound → (Number.ofNat i).lt (.ofNat bound) = true →
      Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1)) →
      Counts bound (i+1) → Counts bound i

theorem counted {i n limit : Nat} (total : i+n = limit) (checked : loop limit i n = true) :
    Counts limit i := by
  induction n generalizing i with
  | zero =>
    rw [loop,Bool.not_eq_true'] at checked
    exact .done total checked
  | succ n ih =>
    rw [loop] at checked
    obtain ⟨ok,next⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨cmp,step⟩ := Bool.and_eq_true_iff.mp ok
    have h : i+1+n = limit := by rw [Nat.succ_add]; exact total
    have inside : i < limit := h ▸ Nat.le_add_right _ _
    exact .go inside cmp (of_decide_eq_true step) (ih h next)

theorem outer : Counts count 0 := counted (n:=count) rfl (by kernel_rfl)

theorem inner (m : Method) : Counts m.width 0 := by
  apply counted (n:=m.width) (Nat.zero_add _)
  cases m <;> kernel_rfl

inductive Loop (m : Method) (e : Element) (f : Factory) (le : Bool) :
    Nat → Bytes → Prop where
  | done : i = count → Loop m e f le i h
  | nextRow : i < count → atIndex (column count) i = some nan → Passages m e f le i c s →
      Admits Update.word c → Admits Update.word s →
      (∀ cp sp, Admits cp c → Admits sp s →
        Compared m e f le i h (allocated h i cp c) (next h i cp sp c s)) →
      (∀ cp sp, Admits cp c → Admits sp s →
        Loop m e f le (i+1) (next h i cp sp c s)) →
      Loop m e f le i h

theorem traversed {e : Element} {f : Factory} {flags : Features} {i : Nat}
    (is : Float e) (seen : f ∈ factories .mutable flags)
    (m : Method) (le : Bool) (steps : Counts count i) (mem : Bytes) : Loop m e f le i mem := by
  induction steps generalizing mem with
  | done stop _ => exact .done stop
  | @go i hit _ _ _ rest =>
    obtain ⟨_,_,route⟩ := prepared is seen m le i
    exact .nextRow hit (nan_at hit) route route.copied.admits route.stores.admits
      (fun _ _ cc sc => compared route mem cc sc) (fun _ _ _ _ => rest _)
end JsProof.Test262.TypedNaNCompare
