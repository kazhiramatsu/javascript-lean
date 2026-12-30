import Test262IntlCanonicalReturnResult
import Test262IntlLocaleRangeNumbers
import ObjectArraySetLengthLaws
import ObjectArraySetLengthCalls
import ObjectDelete
import Test262IntlCanonicalReturnShape
import Test262IntlLanguageTagsLoop

/-!
The helper increments length, reads, restores and attempts deletion.
Later the test grows it again, then converts a nonnumeric string
twice. Abrupt completion preserves the existing array on both paths.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 180000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open Assign (lengthKey)
open Arrays (lengthDesc withLength)
open Arrays.SetLength (Invoked Sets applied_iff)
open ArrayCallback (indexValue)
open Intl.Canonical (output)
open IntlConstruction.Read (ascii)

def methods : Arrays.SetLength.Methods Unit :=
  ⟨{IntlCanonical.strings with codec:=IntlLocaleRange.codec},
    ⟨IntlCanonical.calls,fun _ _ => false⟩,2⟩

def wrote (h : Memory) (i : ObjectId) (v : Objects.Value) (t : Memory) :=
  ∀ mode, Invoked methods i (.assign mode v) h (.normal v,t)

theorem write {h : Memory} {i o v t} {old : Nat} (node : h.node i = some o)
    (length : o.own lengthKey = some (lengthDesc old true))
    (ok : Arrays.SetLength.apply methods.numbers 2 i {value:=some v} h =
      some (.normal true,t)) : wrote h i v t := by
  have update : Sets methods i v h (.normal true,t) :=
    .write node length (applied_iff.mp ok)
  intro mode
  exact ⟨_,update,by cases mode <;> rfl⟩

theorem change {h : Memory} {i o n t} {old : Nat} (node : h.node i = some o)
    (length : o.own lengthKey = some (lengthDesc old true))
    (small : old ≤ Arrays.maxLength)
    (compare : Arrays.SetLength.compare (.ofNat n) (.ofNat n) = true)
    (nat : RegExpSplit.uint (.ofNat n) = n)
    (resize : Arrays.changeSize o old true {value:=some (indexValue n)} n = (true,t)) :
    wrote h i (indexValue n) (h.setNode i t) := by
  apply write node length
  change Arrays.SetLength.commit 2 i {value:=some (indexValue n)} (.ofNat n) (.ofNat n) h = _
  have read : Arrays.lengthOf o = some (old,true) := by
    rw [Arrays.lengthOf,length,Arrays.lengthDesc]
    change (Arrays.asLength (.ofNat old)).map _ = _
    rw [Arrays.asLength_natural small]; rfl
  have done : Arrays.SetLength.Commits 2 i {value:=some (indexValue n)}
      (.ofNat n) (.ofNat n) h _ := .resized compare node read
  rw [nat,resize] at done
  exact Arrays.SetLength.commit_iff.mpr done

def bad := Intl.Locales.text (ascii "Leo")
def next (h : Memory) := (h.allocate {prototype:=some 2}).2

theorem invalid {h : Memory} {i o} (node : h.node i = some o)
    (length : o.own lengthKey = some (lengthDesc 42 true)) (mode : Bool) :
    Invoked methods i (.assign mode bad) h (.throwValue (.object h.nodes.length),next h) := by
  have step : Arrays.SetLength.Converted methods.numbers bad h (.normal .nan,h) :=
    Strings.coerce_iff.mp rfl
  have update : Sets methods i bad h (Arrays.SetLength.range 2 h) :=
    .write node length (Outcome.Follows.normal step (Outcome.Follows.normal step
      (Arrays.SetLength.Commits.rangeError Arrays.SetLength.zero.2.2.2)))
  exact ⟨_,update,by cases mode <;> rfl⟩

def extend (h : Memory) (i : Nat) (o : Object) := h.setNode i (withLength o 3 true)
def restore (h : Memory) (i : Nat) (o : Object) := (extend h i o).setNode i o
def large (h : Memory) (i : Nat) (o : Object) := (restore h i o).setNode i (withLength o 42 true)

structure Length (h : Memory) (i : ObjectId) (o : Object) : Prop where
  shape : o.own lengthKey = some (.data (indexValue 2) true false false)
  increment : IntlLanguageTags.increment (.ofNat 2) = some (.ofNat 3)
  extend : wrote h i (indexValue 3) (extend h i o)
  confirm : ∀ call, Get call (IntlCanonicalReturn.extend h i o) i lengthKey (.object i) 1
    (.normal (indexValue 3),IntlCanonicalReturn.extend h i o)
  restore : wrote (IntlCanonicalReturn.extend h i o) i (indexValue 2) (restore h i o)
  retained : Deletion.Removed (IntlCanonicalReturn.restore h i o) i lengthKey
    (.normal false,IntlCanonicalReturn.restore h i o)
  assigned : wrote (IntlCanonicalReturn.restore h i o) i (indexValue 42) (large h i o)
  actual : ∀ call, Get call (large h i o) i lengthKey (.object i) 1
    (.normal (indexValue 42),large h i o)
  rejected : ∀ mode, Invoked methods i (.assign mode bad) (large h i o)
    (.throwValue (.object (large h i o).nodes.length),next (large h i o))
  error : (next (large h i o)).node (large h i o).nodes.length = some {prototype:=some 2}
  preserved : (next (large h i o)).node i = some (withLength o 42 true)

theorem length {h : Memory} {i x y} (node : h.node i = some (output 1 [x,y])) :
    Length h i (output 1 [x,y]) := by
  have three := Heap.node_setNode node (withLength (output 1 [x,y]) 3 true)
  have two := Heap.node_setNode three (output 1 [x,y])
  have grown := Heap.node_setNode two (withLength (output 1 [x,y]) 42 true)
  refine ⟨rfl,IntlLanguageTags.increases (i:=2) (by decide),?_,?_,?_,?_,?_,?_,invalid grown rfl,
    Heap.node_allocate _ _,Heap.allocate_preserves grown _⟩
  · exact change (old:=2) (n:=3) node rfl (by decide) (Arrays.SetLength.same_small (by decide))
      (RegExpSplit.small_uint (by decide))
      (grow rfl (by decide) (by decide))
  · exact fun _ => ⟨_,.own three rfl,.data⟩
  · exact change (old:=3) (n:=2) three rfl (by decide) (Arrays.SetLength.same_small (by decide))
      (RegExpSplit.small_uint (by decide)) (decrease x y)
  · exact .locked (d:=lengthDesc 2 true) two rfl rfl
  · exact change (old:=2) (n:=42) two rfl (by decide) (Arrays.SetLength.same_small (by decide))
      (RegExpSplit.small_uint (by decide))
      (grow rfl (by decide) (by decide))
  · exact fun _ => ⟨_,.own grown rfl,.data⟩

end JsProof.Test262.IntlCanonicalReturn
