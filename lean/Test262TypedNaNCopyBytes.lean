import Test262TypedNaNCopyInputs

/-!
The Uint8Array projections need distinct offsets and can have fixed or
tracking lengths. A raw byte equality implies the exact comparison of
all Uint8 elements, for either byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)

def octets (id b start size cap : Nat) (auto : Bool) : Witness :=
  ⟨id,⟨.uint8,b,start,if auto then none else some size⟩,.live cap⟩

def left (n : Nat) := octets firstId bufferId 0 n (n+n) false
def right (n : Nat) (f : Factory) := octets secondId bufferId n n (n+n) (tracks f)

theorem fixed (id b start n cap : Nat) (fits : start+n ≤ cap) :
    (octets id b start n cap false).length = some n := by
  let v := TypedArrays.View.mk .uint8 b start (some n)
  have bound : v.Fits cap := by
    apply (TypedArrays.fixed_iff (count:=n) rfl).mpr
    change start+n*1 ≤ cap
    rw [Nat.mul_one]
    exact fits
  exact TypedArrays.live_length (i:=id) bound

theorem first (n : Nat) : (left n).length = some n :=
  fixed _ _ _ _ _ (by rw [Nat.zero_add]; exact Nat.le_add_right _ _)

theorem last (n : Nat) (f : Factory) : (right n f).length = some n := by
  rw [right]
  cases tracks f
  · exact fixed _ _ _ _ _ (Nat.le_refl _)
  · have bound : n ≤ n+n := Nat.le_add_right _ _
    have size := TypedArrays.tracking_length (i:=secondId)
      (v:=⟨.uint8,bufferId,n,none⟩) rfl bound
    change _ = some ((n+n-n)/1) at size
    rw [Nat.add_sub_cancel,Nat.div_one] at size
    exact size

structure Equal (a b : Witness) (n : Nat) (h : Bytes) : Prop where
  first : a.length = some n
  second : b.length = some n
  values : ∀ le i, i < n → (Snapshot.mk a le h).value i = (Snapshot.mk b le h).value i

theorem equal {id j a b lo hi n m l : Nat} {h : Bytes} {auto track : Bool}
    (left : (octets id a lo n m auto).length = some n)
    (right : (octets j b hi n l track).length = some n)
    (same : ∀ i, i < n → h a (lo+i) = h b (hi+i)) :
    Equal (octets id a lo n m auto) (octets j b hi n l track) n h := by
  refine ⟨left,right,?_⟩
  intro le i within
  change (TypedArrayResize.format .uint8).decode (DataViews.pack (h a) le (lo + i*1) 1) =
    (TypedArrayResize.format .uint8).decode (DataViews.pack (h b) le (hi + i*1) 1)
  rw [Nat.mul_one]
  apply congrArg
  simp only [DataViews.pack,same i within]

def front (a : Nat) (n : Nat) := octets firstId a 0 n n false
def back (b : Nat) (n : Nat) := octets secondId b 0 n n false

theorem whole {a b n : Nat} {h : Bytes}
    (same : ∀ i, i < n → h a i = h b i) :
    Equal (front a n) (back b n) n h :=
  equal (fixed firstId a 0 n n (Nat.le_of_eq (Nat.zero_add n)))
    (fixed secondId b 0 n n (Nat.le_of_eq (Nat.zero_add n)))
    (fun i within => by rw [Nat.zero_add];exact same i within)
end JsProof.Test262.TypedNaNCopy
