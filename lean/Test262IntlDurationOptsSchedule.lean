import Test262IntlDurationOptsCalls
import Test262IntlTestStringChanges

/-!
Expand every call of the string-valued testOption harness. Source values are defined separately from the admitted ECMA options. The first value is also converted through a method object and changes case in the invalid branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects


open Intl.Duration (Axis)
open Intl.Options (ascii)
open Intl.TestString (Input Trial Stage)
set_option exponentiation.threshold 4096

def dates : List Axis := [.years,.months,.weeks,.days]
def all : List Axis := dates ++ [.hours,.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]

def extras : Axis → List String
  | .hours | .minutes | .seconds => ["numeric","2-digit"]
  | .milliseconds | .microseconds | .nanoseconds => ["numeric"]
  | _ => []

def values (k : Axis) := ["long","short","narrow"] ++ extras k

def first := ascii "long"
def changed := ascii "LONG"
def fallback := ascii "short"
def method : Input := .method first

def tasks (k : Axis) : List Trial :=
  (values k).map (fun s => ⟨.text (ascii s),.success (ascii s)⟩) ++
    [⟨method,.success first⟩] ++ Intl.TestString.rejected changed ++
    [⟨.missing,.success fallback⟩]

def run (k : Axis) (two : Bool) := (tasks k).all (checks two k)
def count (ks : List Axis) := (ks.flatMap tasks).length

theorem sizes : count all = 99 ∧ count dates = 36 ∧ (Intl.TestString.rejected changed).length = 4 :=
  ⟨rfl,rfl,rfl⟩

structure Ran (k : Axis) (two : Bool) : Prop where
  helper : Series two k (tasks k)
  constructor : Converted k method first
  expected : Converted k method first
  caseChange : Strings.Casing.Transformed .upper first changed ∧ changed ≠ first
  number : NumberText.render (.ofInt (-1)) = some (ascii "-1")

theorem ran {k two} (ok : run k two = true) : Ran k two := by
  refine ⟨series ok,convertedAt _ (by rfl) rfl,convertedAt _ (by rfl) rfl,?_,IntlTestString.minusOne.1⟩
  exact ⟨Strings.Casing.transform_iff.mp (by kernel_rfl),by decide⟩

end JsProof.Test262.IntlDurationOpts
