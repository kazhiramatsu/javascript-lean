import Test262IntlCanonicalPowerNumber
import ObjectIntlCanonicalEffect

/-!
The index getter cannot be reached for a zero length. Conversely any
positive length performs HasProperty and Get on index zero, allocating
an Error before walking the rest. The proof is independent of the
numeric size of a positive length, including the maximum safe integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open Intl.Canonical (output Ops Tags Created Traversed Visited Checks Gets normal run)
open Intl.Canonical.Effect (Log Memory log realm ordinary getter failure)
open ArraySearch (truncate toLength)
open Assign (indexKey lengthKey)

structure Done (ops : Ops Log) (h t : Memory) (xs : Tags) : Prop where
  path : Traversed ops 3 h (.normal xs,t)
  allocated : Created ops.arrayProto t xs
  calls : ∀ self, run ops h self (.object 3) = some (normal ops.arrayProto t xs)

theorem done {ops : Ops Log} {h t : Memory} {xs}
    (outside : ops.locale h 3 = none) (path : Traversed ops 3 h (.normal xs,t))
    (small : xs.length ≤ Arrays.maxLength) : Done ops h t xs := by
  have scan : Intl.Canonical.collectInput ops h (.object 3) = some (.normal xs,t) := by
    rw [Intl.Canonical.collectInput.eq_def]
    dsimp only
    have no : Intl.Canonical.slot ops h (.object 3) = none := outside
    rw [no]
    exact Intl.Canonical.scan_iff.mpr path
  have out := Intl.Canonical.success scan small
  exact ⟨path,out.1,out.2⟩

namespace Power
open Intl.Canonical.Effect (accessor ops inert)
def target (n : Number) := ordinary.put lengthKey (.fresh (.primitive (.number n)))
def home (n : Number) := realm (target n) ordinary
def start (n : Number) := (home n).setNode 3 ((target n).put (indexKey 0) getter)
def seen (n : Number) := log (start n) .length
def has (n : Number) := log (seen n) (.has 0)
def read (n : Number) := log (has n) (.read 0)
def called (n : Number) := log (read n) (.call 6 (.object 3) [])
def failed (n : Number) := ((called n).allocate {prototype:=some 8}).2
def api := ops failure inert

theorem install (n) : accessor (home n) (indexKey 0) = some (.normal (.object 3),start n) := rfl

theorem visit {n : Number} {out} (path : Visited api 3 (toLength (truncate n)) 0 [] (seen n) out) :
    Traversed api 3 (start n) out := by
  have read : api.indexed.get (start n) 3 lengthKey =
      some (.normal (.primitive (.number n)),seen n) := rfl
  have number : Strings.Coerced api.strings (seen n) (.primitive (.number n)) .number
      api.strings.codec.asNumber (.normal n,seen n) := Strings.coerce_iff.mp rfl
  exact .normal read (.normal number path)

structure Thrown (n : Number) : Prop where
  getter : Get failure (read n) 3 (indexKey 0) (.object 3) 2 (.throwValue (.object 9),failed n)
  brand : (failed n).node 9 = some {prototype:=some 8}
  path : Traversed api 3 (start n) (.throwValue (.object 9),failed n)
  calls : ∀ self, run api (start n) self (.object 3) = some (.throwValue (.object 9),failed n)
  events : (failed n).extra = [.length,.has 0,.read 0,.call 6 (.object 3) []]

theorem thrown {n : Number} (positive : toLength (truncate n) ≠ 0) : Thrown n := by
  have get : Get failure (read n) 3 (indexKey 0) (.object 3) 2
      (.throwValue (.object 9),failed n) := get_iff.mpr rfl
  have check : Checks api 3 0 [] (seen n) (.throwValue (.object 9),failed n) := by
    refine .normal (a:=true) (t:=has n) rfl ?_
    change Gets api 3 0 [] (has n) _
    exact Outcome.Follows.thrown (get_iff.mp get)
  have path : Traversed api 3 (start n) (.throwValue (.object 9),failed n) := by
    apply visit
    cases tag : toLength (truncate n) with
    | zero => exact False.elim (positive tag)
    | succ => rw [Visited]; exact .thrown check
  exact ⟨get,rfl,path,Intl.Canonical.Effect.thrown rfl path,rfl⟩

theorem empty_iff (n : Number) : Done api (start n) (seen n) [] ↔ toLength (truncate n) = 0 := by
  constructor
  · intro ok
    cases tag : toLength (truncate n) with
    | zero => rfl
    | succ k =>
      have err := thrown (n:=n) (by rw [tag]; exact Nat.succ_ne_zero _)
      have pair := (ok.calls .undef).symm.trans (err.calls .undef)
      cases pair
  · intro zero
    apply done rfl _ (by decide)
    apply visit
    rw [zero]
    rfl

def Successful (p : Number) :=
  ∃ n, offset p = some n ∧ Done api (start n) (seen n) []

theorem successful_iff (p : Number) : Successful p ↔ Safe p := by
  constructor
  · rintro ⟨n,eq,ok⟩; exact ⟨n,eq,(empty_iff _).mp ok⟩
  · rintro ⟨n,eq,zero⟩; exact ⟨n,eq,(empty_iff _).mpr zero⟩

theorem not_safe : ¬ Successful .posZero := by
  intro ok
  obtain ⟨n,eq,zero⟩ := (successful_iff _).mp ok
  rw [control.1] at eq
  cases eq
  rw [control.2] at zero
  cases zero
end Power
end JsProof.Test262.IntlCanonicalPower
