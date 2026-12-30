import Test262IntlCanonicalPowerProof
import Test262IntlLocaleRangeNumbers

/-!
Declare length on array-like objects with Object.defineProperty.
Each accessor receives its own object with no arguments. A Symbol
passes the read and then fails conversion. A thrown Test262Error
instead escapes directly. The second supplied element stays unread.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open Intl.Canonical (normal canonical run Traversed Checks Gets accepted primitive)
open Intl.Canonical.Effect (Log Memory log realm ordinary getter failure inert accessor)
open Intl.Options (ascii)
open Intl.Locales (text)
open Assign (indexKey lengthKey)
open ArraySearch (truncate toLength)

namespace Length
def single (a : Text) := ordinary.put (indexKey 0) (.fresh (text a))
def pair (a b : Text) := (single a).put (indexKey 1) (.fresh (text b))
def before (o : Object) := realm o ordinary
def start (o : Object) := (before o).setNode 3 (o.put lengthKey getter)
def read (o : Object) := log (start o) .length
def called (o : Object) := log (read o) (.call 6 (.object 3) [])
def first (o : Object) := log (log (called o) (.has 0)) (.read 0)
def failed (o : Object) := ((called o).allocate {prototype:=some 8}).2

def returning (v : Objects.Value) : Calls Log := fun id self args h =>
  if id = 6 ∧ self = .object 3 ∧ args = [] then (.normal v,log h (.call id self args))
  else (.typeError,h)

def api (v : Objects.Value) : Intl.Canonical.Ops Log :=
  let base := Intl.Canonical.Effect.ops (returning v) inert
  {base with strings := {base.strings with codec:=IntlLocaleRange.codec}}

def raising := Intl.Canonical.Effect.ops failure inert

theorem readSingle (a : Text) : accessor (before (single a)) lengthKey =
    some (.normal (.object 3),start (single a)) := rfl

theorem readPair (a b : Text) : accessor (before (pair a b)) lengthKey =
    some (.normal (.object 3),start (pair a b)) := rfl

structure Raised (a : Text) : Prop where
  call : Get failure (read (single a)) 3 lengthKey (.object 3) 2
    (.throwValue (.object 9),failed (single a))
  status : Traversed raising 3 (start (single a)) (.throwValue (.object 9),failed (single a))
  thrown : ∀ self, run raising (start (single a)) self (.object 3) =
    some (.throwValue (.object 9),failed (single a))
  error : (failed (single a)).node 9 = some {prototype:=some 8}
  order : (failed (single a)).extra = [.length,.call 6 (.object 3) []]

theorem raised (a : Text) : Raised a := by
  have get : Get failure (read (single a)) 3 lengthKey (.object 3) 2
      (.throwValue (.object 9),failed (single a)) := get_iff.mpr rfl
  have path : Traversed raising 3 (start (single a)) (.throwValue (.object 9),failed (single a)) :=
    .thrown (get_iff.mp get)
  exact ⟨get,path,Intl.Canonical.Effect.thrown rfl path,rfl,rfl⟩

structure Failed (o : Object) : Prop where
  path : Traversed (api (.symbol 1)) 3 (start o) (.typeError,called o)
  result : ∀ self, run (api (.symbol 1)) (start o) self (.object 3) = some (.typeError,called o)
  order : (called o).extra = [.length,.call 6 (.object 3) []]

theorem symbol (a b : Text) : Failed (pair a b) := by
  let s := api (.symbol 1)
  have getter : s.indexed.get (start (pair a b)) 3 lengthKey =
      some (.normal (.symbol 1),called (pair a b)) := rfl
  have bad : Strings.Coerced s.strings (called (pair a b)) (.symbol 1) .number
      s.strings.codec.asNumber (.typeError,called (pair a b)) := Strings.coerce_iff.mp rfl
  have path : Traversed s 3 (start (pair a b)) (.typeError,called (pair a b)) :=
    .normal getter (.typeError bad)
  have scan : Intl.Canonical.collectInput s (start (pair a b)) (.object 3) =
      some (.typeError,called (pair a b)) := Intl.Canonical.scan_iff.mpr path
  refine ⟨path,?_,rfl⟩
  intro self
  change run s _ _ _ = _
  rw [run,scan]
  rfl

theorem one {a x : Text} (b : Text) {n : Number} (v : Objects.Value)
    (got : Strings.toNumber (api v).strings (called (pair a b)) v =
      some (.normal n,called (pair a b))) (length : toLength (truncate n) = 1)
    (ok : canonical a = some x) :
    Done (api v) (start (pair a b)) (first (pair a b)) [x] := by
  let o := pair a b
  have getter : (api v).indexed.get (start o) 3 lengthKey = some (.normal v,called o) := rfl
  have check : Checks (api v) 3 0 [] (called o) (.normal [x],first o) := by
    refine .normal (a:=true) (t:=log (called o) (.has 0)) rfl ?_
    change Gets (api v) 3 0 [] (log (called o) (.has 0)) _
    exact .normal (a:=text a) (t:=first o) rfl (.normal (primitive _ ok) (.addTag ok (accepted ok)))
  apply done rfl _ (by change 1 ≤ Arrays.maxLength; decide)
  refine .normal getter (.normal (Strings.coerce_iff.mp got) ?_)
  rw [length,Intl.Canonical.Visited]
  exact .normal check rfl

def oneText := text (ascii "1")
def num (x : Number) := Objects.Value.primitive (.number x)

theorem oneValue (h : Memory) : Strings.toNumber (api oneText).strings h oneText =
    some (.normal (.ofNat 1),h) := by
  have converted : (api oneText).strings.codec.asNumber oneText = some (.normal (.ofNat 1)) :=
    by kernel_rfl
  exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) converted)

theorem string {a x : Text} (b : Text) (ok : canonical a = some x) :
    Done (api oneText) (start (pair a b)) (first (pair a b)) [x] :=
  one b (n:=.ofNat 1) oneText (oneValue _) (ArraySearch.length_nat (by decide)) ok

theorem decimal {a x : Text} (b : Text) (ok : canonical a = some x) :
    Done (api (num tenth)) (start (pair a b)) (first (pair a b)) [x] :=
  one b (n:=tenth) (num tenth) rfl fraction.2 ok

theorem infinity (a b : Text) :
    Done (api (num .negInfinity)) (start (pair a b)) (called (pair a b)) [] := by
  let s := api (num .negInfinity)
  have getter : s.indexed.get (start (pair a b)) 3 lengthKey =
      some (.normal (num .negInfinity),called (pair a b)) := rfl
  have unboxed : Strings.Coerced s.strings (called (pair a b)) (num .negInfinity) .number
      s.strings.codec.asNumber (.normal .negInfinity,called (pair a b)) :=
    Strings.coerce_iff.mp rfl
  apply done rfl _ (by decide)
  exact .normal getter (.normal unboxed rfl)
end Length

end JsProof.Test262.IntlCanonicalPower
