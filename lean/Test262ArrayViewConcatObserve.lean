import Test262ArrayViewConcatBytes

/-!
The successful paths imply the exact observable array lengths and
every entry read by assert.compareArray. The hidden local receiver
is renamed to object 1 at each concat call. The duplicated arguments
of each unspread call retain that same identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open Arrays (maxLength)
open CountedLoop (value Increment)
open DataViews (Bytes zeros)
open TypedArrayResize (format codec)
open ArrayConcat.Indexed (Input Expanded SameObjectTwice expanded paired)
open TypedArrays.Naturals (Exact)
set_option exponentiation.threshold 4096

open ArrayConcat.Indexed (ops fresh tracks)
open ArrayConcat (Executes)

def Shows (s : Input) (len : Nat) (expected : Nat → Option V) :=
  ∃ h : ArrayConcat.Indexed.Memory,
    Executes (ops s true) fresh (.object 0) [.object 1]
      (.normal (.object 2),h) s.declared ∧
    h.extra.size = value len ∧
    ∀ i, i < len → h.extra.own i = expected i

def Both (s : Input) (xs : Nat → Nat) :=
  SameObjectTwice s ∧ Shows s s.declared (fun i => some (value (xs i)))

theorem showed {a : Fixed} {xs : Nat → Nat} {little : Bool} {h : Bytes}
    (live : Image a little xs h) (small : a.count ≤ maxLength) :
    Both (provided a little h a.count) xs := by
  let s := provided a little h a.count
  obtain ⟨t,exec,size,output⟩ := expanded (s:=s) small
  refine ⟨paired _,t,exec,size,?_⟩
  intro i lt
  rw [output,ite_eq_left lt,Input.slot,ite_eq_left (show i < s.width from lt)]
  exact congrArg some (live _ lt)

def single (e : Element) : Fixed := ⟨6,7,e,1⟩

def shadow (e : Element) (little : Bool) (n : Nat) :=
  provided (single e) little zeros n

def expected (e : Element) (little : Bool) (i : Nat) :=
  if i = 0 then some ((single e).get (format e) little 0 zeros) else none

theorem special (e : Element) (little : Bool) {k n : Nat}
    (fit : n ≤ maxLength) (eq : max k 1 = n) :
    Shows (shadow e little n) (max k 1) (expected e little) := by
  obtain ⟨t,exec,size,output⟩ := expanded (s:=shadow e little n) fit
  rw [eq]
  refine ⟨t,exec,size,?_⟩
  intro i lt
  have inside : i < (shadow e little n).declared := lt
  rw [output,ite_eq_left inside]
  cases i with
  | zero => rfl
  | succ j =>
    exact ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le j)))

structure Assertions (e : Element) (n k publicLength : Nat) (little : Bool)
    (xs : Nat → Nat) (h t : Bytes) : Prop where
  writes : Constructed e n little xs h t
  fromArray : Both (provided (fromItems e n) little t n) xs
  byLength : Both (provided (direct e n) little t n) xs
  ownLength : Shows (shadow e little publicLength) (max k 1) (expected e little)

theorem assertions (e : Element) (n : Nat) (little : Bool) (bounded : n ≤ maxLength)
    {xs : Nat → Nat} (exact : ∀ i, i < n → Exact (format e) (xs i))
    {k publicLength : Nat} (safe : publicLength ≤ maxLength) (eq : max k 1 = publicLength) :
    ∃ h t, Assertions e n k publicLength little xs h t := by
  obtain ⟨h,t,written⟩ := emitted e n little bounded exact
  exact ⟨h,t,written,showed written.second bounded,showed written.first bounded,
    special e little safe eq⟩
end JsProof.Test262.ArrayViewConcat
