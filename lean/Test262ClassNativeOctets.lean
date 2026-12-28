import Test262ClassNativeTyped
import ObjectTag
import ObjectBufferInteger

/-!
Uint8Array stores use the integer conversion and the ordinary backing
byte law. Frame preservation at the first index follows for every
initial memory, starting byte and byte order. Own tag overrides are
excluded by the grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

namespace Octets
open DataViews (Bytes Span residue integral)

def value (n : Nat) := residue 1 (integral (.ofNat n))

def span (b i : Nat) (little : Bool) : Span := ⟨b,i,1,little⟩

def write (b i n : Nat) (little : Bool) (h : Bytes) :=
  (span b i little).write (value n) h

def tag (k : Element) := Tagging.render (Tagging.builtin false {}) (str k.name)

theorem byte (n : Nat) (small : n ≤ 65535) : value n = n % 256 := by
  have exactNat : integral (.ofNat n) = Int.ofNat n :=
    DataViews.integral_exact (n := Int.ofNat n) (Nat.le_trans small (by decide))
  rw [value,exactNat,residue]
  rfl

theorem read_after (b i n : Nat) (little : Bool) (h : Bytes) :
    (span b i little).read (write b i n little h) = value n := by
  have limit : value n < 256^(span b i little).width := DataViews.residue_bound _ _
  exact ((span b i little).stores _ h).recovered.trans (Nat.mod_eq_of_lt limit)

theorem disjoint (b : Nat) {i j : Nat} (ne : i ≠ j) (little : Bool) :
    (span b j little).Apart (span b i little) := by
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact .inr (.inr lt)
  · exact .inr (.inl gt)

theorem read_both (b i j x y : Nat) (little : Bool) (h : Bytes) (ne : i ≠ j) :
    let before := write b i x little h
    let after := write b j y little before
    DataViews.Stores (span b i little) (value x) h before ∧
    DataViews.Stores (span b j little) (value y) before after ∧
    (span b i little).read after = value x ∧ (span b j little).read after = value y := by
  have first := (span b i little).stores (value x) h
  have second := (span b j little).stores (value y) (write b i x little h)
  exact ⟨first,second,(second.framed (disjoint b ne little)).trans (read_after ..),read_after ..⟩

def checked (p : Stores) (a : Fixed) :=
  decide (a.kind = .uint8 ∧ p.i < a.count ∧ p.j < a.count ∧ p.i ≠ p.j ∧
    p.x ≤ 65535 ∧ p.y ≤ 65535 ∧
    a.record.length = some p.length ∧ a.record.byteLength = p.bytes ∧
    p.left = value p.x ∧ p.right = value p.y ∧ tag a.kind = .primitive (.text p.label))

def Written (p : Stores) (a : Fixed) :=
  a.kind = .uint8 ∧ p.i < a.count ∧ p.j < a.count ∧ p.i ≠ p.j ∧
  a.record.length = some p.length ∧ a.record.byteLength = p.bytes ∧
  tag a.kind = .primitive (.text p.label) ∧ p.left = p.x % 256 ∧ p.right = p.y % 256 ∧
  ∀ little h, ∃ k t,
    DataViews.Stores (span a.buffer p.i little) (value p.x) h k ∧
    DataViews.Stores (span a.buffer p.j little) (value p.y) k t ∧
    (span a.buffer p.i little).read t = p.left ∧ (span a.buffer p.j little).read t = p.right

theorem observed {p : Stores} {a : Fixed} (ok : checked p a = true) : Written p a := by
  obtain ⟨k,i,j,ne,x,y,len,bytes,l,r,t⟩ := of_decide_eq_true ok
  refine ⟨k,i,j,ne,len,bytes,t,l.trans (byte _ x),r.trans (byte _ y),?_⟩
  intro little h
  obtain ⟨a,b,u,v⟩ := read_both a.buffer p.i p.j p.x p.y little h ne
  exact ⟨_,_,a,b,u.trans l.symm,v.trans r.symm⟩

end Octets
end JsProof.Test262.ClassNative
