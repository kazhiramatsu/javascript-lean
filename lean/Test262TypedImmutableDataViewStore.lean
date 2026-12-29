import Test262TypedImmutableDataViewGate
import ObjectBufferLockCopy
import ObjectDataViewAllocation

/-!
Two allocation sites and a consumed source buffer. The control DataView is created only for the second read. Byte projection uses the immutable transfer copy on the fresh zero-initialized block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)
open JsProof.Objects.DataViews (Bytes zeros)
open JsProof.Objects.Buffers
open JsProof.Objects.TypedArrays (Capacity)

inductive Site where
  | frozen | control
  deriving Repr,DecidableEq

def source : ObjectId := 1
def Site.buffer : Site → ObjectId | .frozen => 2 | .control => 4
def Site.view : Site → ObjectId | .frozen => 3 | .control => 5
def Site.receiver (site : Site) := Objects.Value.object site.view
def Site.slot (site : Site) : Slot := ⟨site.buffer,0,some 8⟩

def initial : Lock.Buffer := Lock.receiver 8 none
def destination : Lock.Buffer := ⟨.array 8 none,true⟩
def detached : Lock.Buffer := ⟨.detached none,false⟩
def data := Move.copied source Site.frozen.buffer 8 8 zeros

def buffers (reference : Bool) (id : ObjectId) : Option Lock.Buffer :=
  if id = source then some detached
  else if id = Site.frozen.buffer then some destination
  else if reference && id == Site.control.buffer then some initial
  else none

def slots (reference : Bool) (id : ObjectId) : Option Slot :=
  if id = Site.frozen.view then some Site.frozen.slot
  else if reference && id == Site.control.view then some Site.control.slot
  else none

def locked (reference : Bool) (id : ObjectId) :=
  (buffers reference id).any (·.immutable)

def measure (reference : Bool) (id : ObjectId) : Capacity :=
  match buffers reference id with
  | some ⟨.array n _,_⟩ => .live n
  | _ => .detached

def Site.reference : Site → Bool | .frozen => false | .control => true

def Site.input (site : Site) : DataViews.Construction.Input Unit where
  newTarget := true
  buffer := some site.buffer
  fixed := true
  offset := fun s => (.ok 0,s)
  count := none
  observe := fun _ => measure site.reference

def Site.created (site : Site) : DataViews.Construction.Created := ⟨site.view,6⟩

def Constructed (site : Site) :=
  DataViews.Construction.Constructs site.input (fun h => (.ok site.created,h)) ()
    (.ok ⟨site.created,site.slot⟩,())

theorem constructed (site : Site) : Constructed site := by
  apply DataViews.Construction.constructs_iff.mp
  cases site <;> rfl

structure Prepared : Prop where
  count : DataViews.toIndex (.ofNat 8) = .ok 8
  factory : Buffers.Slots.create false 8 none = some initial.slots
  moved : Lock.Transferred .immutable initial Lock.sameLength ()
    (⟨detached,.ok destination⟩,())
  copied : Move.Copy source Site.frozen.buffer 8 8 zeros data
  view : Constructed .frozen
  initialRead : DataViews.read (slots false) Site.frozen.receiver =
    some (Site.frozen.view,Site.frozen.slot)
  noAlias : Site.control.buffer ≠ Site.frozen.buffer ∧
    buffers false Site.control.buffer = none ∧ slots false Site.control.view = none
  ordinary : Constructed .control
  lockedRead : locked true Site.frozen.buffer = true ∧ locked true Site.control.buffer = false
  preserved : buffers true Site.frozen.buffer = buffers false Site.frozen.buffer ∧
    slots true Site.frozen.view = slots false Site.frozen.view
  clean : ∀ site : Site, ∀ j, data site.buffer j = 0

theorem prepared : Prepared := by
  refine ⟨DataViews.index_natural (by decide),rfl,
    Lock.transfer_iff.mp (Lock.first_freeze 8 none () (by decide)),
    Move.copy_bytes (by decide) 8 8 zeros,constructed _,rfl,
    ⟨by decide,rfl,rfl⟩,constructed _,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  intro site j
  cases site with
  | control => rfl
  | frozen =>
    change (if j < min 8 8 then zeros source j else (0 : UInt8)) = 0
    split <;> rfl

theorem address (site : Site) (f : Format) (write : Bool) :
    DataViews.locate site.slot site.view (measure site.reference site.buffer)
      ⟨write,f⟩ 0 = .ok 0 := by
  have cap : measure site.reference site.buffer = .live 8 := by cases site <;> rfl
  rw [cap]
  apply DataViews.located_iff.mpr
  exact ⟨8,DataViews.fixed_size rfl (Nat.le_refl 8),by rw [Nat.zero_add];exact f.bounds.2,rfl⟩

end JsProof.Test262.TypedImmutableDataView
