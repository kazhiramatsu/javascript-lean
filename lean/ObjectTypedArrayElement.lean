import ObjectTypedArray
import ObjectBufferReplay

/-! Fixed, live typed arrays over private backing blocks. A byte codec
consumes a scalar after any required coercion, including clamping.
All operations share the same agent byte order. A fixed block can
also represent an unobserved SharedArrayBuffer in a single agent.
There is no model of concurrent reads or writes here.

ECMA-262 (2025) §§10.4.5.16–18 and 25.1.3.14–18. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.TypedArrays
open DataViews

structure Fixed where
  id : ObjectId
  buffer : ObjectId
  kind : Element
  count : Nat

def Fixed.size (a : Fixed) := a.count * a.kind.bytes

def Fixed.view (a : Fixed) : View := ⟨a.kind,a.buffer,0,some a.count⟩

def Fixed.record (a : Fixed) : Witness := ⟨a.id,a.view,.live a.size⟩

theorem Fixed.fits (a : Fixed) : a.view.Fits a.size := by
  apply (fixed_iff (count := a.count) rfl).mpr
  change 0 + a.size ≤ a.size
  rw [Nat.zero_add]
  exact Nat.le_refl _

theorem Fixed.validated (a : Fixed) {slots : Slots} {load : Observe}
    (present : slots a.id = some a.view) (live : load a.buffer = .live a.size) :
    validate slots load (.object a.id) = .normal a.record :=
  accepted_iff.mpr ⟨a.id,a.view,a.size,rfl,present,live,a.fits,rfl⟩

theorem Fixed.length (a : Fixed) : a.record.length = some a.count :=
  live_length a.fits

def Fixed.span (a : Fixed) (little : Bool) (i : Nat) : Span :=
  ⟨a.buffer,i*a.kind.bytes,a.kind.bytes,little⟩

theorem Fixed.inside (a : Fixed) {i : Nat} (ok : i < a.count) (little : Bool) :
    (a.span little i).start + (a.span little i).width ≤ a.size := by
  change i*a.kind.bytes + a.kind.bytes ≤ a.count*a.kind.bytes
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ok

def Fixed.get (a : Fixed) (f : Format) (little : Bool) (i : Nat) (h : Bytes) : Value :=
  if i < a.count then f.decode ((a.span little i).read h) else .undef

theorem Fixed.out_of_range (a : Fixed) {i : Nat} (bad : a.count ≤ i)
    (f : Format) (little : Bool) (h : Bytes) :
    a.get f little i h = .undef := by
  rw [Fixed.get,ite_eq_right (Nat.not_lt_of_ge bad)]

structure SetRead (a : Fixed) (f : Format) (little : Bool) (i : Nat)
    (x y : Value) (h k : Bytes) : Prop where
  width : f.width = a.kind.bytes
  index : i < a.count
  effect : ∃ word nan, f.encode x = some (word,nan) ∧
    Stores (a.span little i) word h k ∧
    ∀ pick, Admits pick [⟨a.span little i,f,word,nan⟩] →
      a.get f little i ((a.span little i).write
        (pick ⟨a.span little i,f,word,nan⟩) h) = y
  observed : a.get f little i k = y

theorem Fixed.setRead (a : Fixed) {f : Format} (little : Bool) {i : Nat} {x y : Value}
    (width : f.width = a.kind.bytes) (ok : i < a.count) {word : Nat} {nan : Bool}
    (encoded : f.encode x = some (word,nan)) (decoded : f.decode word = y)
    (h : Bytes) : ∃ k, SetRead a f little i x y h k := by
  let span := a.span little i
  let update : Update := ⟨span,f,word,nan⟩
  have fit : word < 256^span.width := by
    change word < 256^a.kind.bytes
    rw [← width]
    exact (Format.encoded encoded).1
  have store := span.stores word h
  refine ⟨span.write word h,width,ok,⟨word,nan,encoded,store,?_⟩,?_⟩
  · intro pick allowed
    rw [Fixed.get,ite_eq_left ok,(span.stores (pick update) h).recovered]
    cases flag : nan with
    | false =>
      have forced : pick update = word := (allowed update (.head _)).1 flag
      rw [forced,Nat.mod_eq_of_lt fit,decoded]
    | true =>
      have read : f.decode (pick update % 256^span.width) = .primitive (.number .nan) :=
        (allowed update (.head _)).2 flag
      exact read.trans (((Format.encoded encoded).2 flag).symm.trans decoded)
  · rw [Fixed.get,ite_eq_left ok,store.recovered,Nat.mod_eq_of_lt fit,decoded]

variable {a b : Fixed} {f : Format} {little : Bool} {i : Nat} {x y : Value} {h k : Bytes}

theorem SetRead.outside (ok : SetRead a f little i x y h k)
    {id : ObjectId} {j : Nat} (other : id ≠ a.buffer ∨
      j < i*a.kind.bytes ∨ (i+1)*a.kind.bytes ≤ j) : k id j = h id j := by
  obtain ⟨_,_,_,stored,_⟩ := ok.effect
  rw [Nat.succ_mul] at other
  exact stored.outside id j other

theorem SetRead.distinct (ok : SetRead a f little i x y h k)
    (separate : b.buffer ≠ a.buffer) (g : Format) (j : Nat) :
    b.get g little j k = b.get g little j h := by
  have unchanged : ∀ m, k b.buffer m = h b.buffer m :=
    fun _ => ok.outside (.inl separate)
  have same : (b.span little j).read k = (b.span little j).read h :=
    pack_congr (r := k b.buffer) (s := h b.buffer) (start := j*b.kind.bytes)
      (width := b.kind.bytes) little (fun _ _ => unchanged _)
  rw [Fixed.get,Fixed.get,same]

end JsProof.Objects.TypedArrays
