import Test262BufferCopyPaint

/-!
A successful cell certifies all six assertions. The pre-transfer comparison view stays disjoint from source and destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferCopy
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews

/-- The third buffer is the independent Uint8Array.slice(0,end) result.
All three local buffers are fresh in each iteration. -/
inductive Snapshot (n k : Nat) (h : Bytes) : Bool → Bytes → Prop where
  | grow : n < k → Snapshot n k h true h
  | keep : k ≤ n → Copy 0 4 n k h t →
    (live 4 k none).length = some k → Snapshot n k h false t

def oracle (large : Bool) (n : Nat) (le : Bool) (h : Bytes) (i : Nat) :=
  if large then sizeValue (if i < n then i+1 else 0) else peek 4 h le i

theorem preserved {src dst old next h t} (ok : Copy src dst old next h t)
    {id} (other : id ≠ dst) (le : Bool) (i : Nat) : peek id t le i = peek id h le i := by
  rw [peek,peek,lane_read,lane_read,ok.frame _ other]

theorem Snapshot.agrees {n k le h t u large}
    (saved : Snapshot n k h large t) (moved : Copy 0 2 n k t u)
    (painted : Painted 0 le 0 (patternAt 0 n) d h) (small : n ≤ 255)
    {i} (inside : i < k) : peek 2 u le i = oracle large n le u i := by
  rw [moved.index inside]
  cases saved with
  | grow =>
    dsimp only [oracle,ite_true]
    split
    · rename_i live
      exact painted_byte painted small live
    · rfl
  | keep bound made _ =>
    change (if i < n then _ else _) = peek 4 u le i
    rw [preserved moved (by decide),made.index inside,preserved made (by decide)]

def Lengths (large : Bool) (n : Nat) (arg : Option Nat) : Prop :=
  let k := arg.getD n
  k ≤ ArraySearch.limit ∧ (if large then n < k else k ≤ n)

structure Cell (large : Bool) (n : Nat) (m : Maker) (arg : Option Nat) (le : Bool)
    (h saved after : Bytes) (old target : Buffer) : Prop where
  extent : Lengths large n arg
  init : Made n 0 m (m.limit n) (m.initial n 0)
  view : (live 0 n (m.limit n)).length = some n
  stores : Painted 0 le 0 (patternAt 0 n) (m.initial n 0) h
  expected : Snapshot n (arg.getD n) h large saved
  invoke : transfer .immutable (receiver n (m.limit n)) (requested arg) () =
    some (⟨old,.ok target⟩,())
  bytes : Copy 0 2 n (arg.getD n) saved after

structure Verified (large : Bool) (n : Nat) (arg : Option Nat) (le : Bool)
    (after : Bytes) (old target : Buffer) : Prop where
  detached : inspect .detached (some old.slots) = .normal (flagValue true)
  immutable : enter .getter (some target) = .observed true
  fixed : inspect .resizable (some target.slots) = .normal (flagValue false)
  length : inspect (.byteLength false) (some target.slots) = .normal (sizeValue (arg.getD n))
  maximum : inspect (.maxByteLength false) (some target.slots) = .normal (sizeValue (arg.getD n))
  targetView : (live 2 target.slots.size target.slots.limit).length = some (arg.getD n)
  compare : ∀ i, i < arg.getD n → peek 2 after le i = oracle large n le after i

theorem complete (m : Maker) (le : Bool) (ok : Sized n)
    (bounds : Lengths large n arg) :
    ∃ h saved after old target, Cell large n m arg le h saved after old target := by
  obtain ⟨h,written⟩ := paint_complete 0 0 (m.initial n 0)
    (show 0 + n ≤ 255 from by rw [Nat.zero_add]; exact ok.1)
  have painted := paint_sound written le
  obtain ⟨saved,snapshot⟩ : ∃ t, Snapshot n (arg.getD n) h large t := by
    cases large with
    | false => exact ⟨_,.keep bounds.2 (copy_bytes (by decide) _ _ _) (live_length _ _ _)⟩
    | true => exact ⟨_,.grow bounds.2⟩
  have moved := freeze_commit n (m.limit n) bounds.1
  have copy : Copy 0 2 n (arg.getD n) saved (copied 0 2 n (arg.getD n) saved) :=
    moved.bytes (by decide) saved
  exact ⟨h,saved,_,⟨.detached (m.limit n),false⟩,⟨.array (arg.getD n) none,true⟩,
    bounds,m.ready 0 ok,(m.geometry 0 n).1,painted,snapshot,freeze_length n _ bounds.1,
    copy⟩

theorem Cell.verifies (size : Sized n)
    (done : Cell large n maker arg le h saved after old target) :
    Verified large n arg le after old target := by
  have transferred := done.invoke
  rw [freeze_length n _ done.extent.1] at transferred
  have result := Prod.mk.inj (Option.some.inj transferred)
  have eq := result.1
  unfold frozen at eq
  cases eq
  have moved := freeze_commit n (maker.limit n) done.extent.1
  obtain ⟨d,i,f,l,mx⟩ := freeze_observations moved
  exact ⟨d,i,f,l,mx,live_length 2 _ none,
    fun _ => done.expected.agrees done.bytes done.stores size.1⟩

end JsProof.Test262.BufferCopy
