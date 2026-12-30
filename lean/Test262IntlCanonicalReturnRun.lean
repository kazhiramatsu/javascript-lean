import Test262IntlCanonicalReturnRead
import Test262IntlCanonicalReturnProperty
import Test262IntlCanonicalReturnLength

/-!
Thread the actual deletion states through the three calls. The
literal at id 7 stays live. Ids 8 and 9 lose one element each,
independently of id 10 and its later length checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open Intl.Canonical (output)
open Assign (indexKey)
open IntlCanonical (valid)

def pair (a b : Text) := insert initial [a,b]
def prior (h : Memory) (x y : Text) :=
  discard (insert h [x,y]) 8 (output 1 [x,y]) (indexKey 0) x
def after (h : Memory) (x y : Text) :=
  discard (insert (prior h x y) [x,y]) 9 (output 1 [x,y]) (indexKey 1) y

structure Checks (a b x y : Text) : Prop where
  firstCall : Returned (pair a b) 7 [a,b] [x,y]
  firstProbe : Numeric (insert (pair a b) [x,y]) 8 (output 1 [x,y]) (indexKey 0) x
  secondCall : Returned (prior (pair a b) x y) 7 [a,b] [x,y]
  secondProbe : Numeric (insert (prior (pair a b) x y) [x,y]) 9 (output 1 [x,y]) (indexKey 1) y
  thirdCall : Returned (after (pair a b) x y) 7 [a,b] [x,y]
  thirdProbe : Length (insert (after (pair a b) x y) [x,y]) 10 (output 1 [x,y])

theorem checks {a b x y} (ok : valid (.array [a,b]) [x,y] = true) : Checks a b x y := by
  have one : Returned (pair a b) 7 [a,b] [x,y] := returned rfl ok
  have two : Returned (prior (pair a b) x y) 7 [a,b] [x,y] := by
    apply returned _ ok
    rw [prior,kept (by decide : 7 ≠ 8)]
    exact one.source
  have three : Returned (after (pair a b) x y) 7 [a,b] [x,y] := by
    apply returned _ ok
    rw [after,kept (by decide : 7 ≠ 9)]
    exact two.source
  exact ⟨one,first one.created.node,two,second two.created.node,three,length three.created.node⟩

def verify : Profile → Program → Bool
  | .plain,.fresh _ b x | .array,.poison b x => valid (.array [b]) [x]
  | .property,.descriptor a b x y => valid (.array [a,b]) [x,y]
  | _,_ => false

def Observed : Profile → Program → Prop
  | .plain,.fresh a b x => Fresh a b x
  | .array,.poison b x => Poison b x
  | .property,.descriptor a b x y => Checks a b x y
  | _,_ => False

structure Passed (profile : Profile) (p : Program) : Prop where
  static : IntlLanguageTags.Static
  effects : Observed profile p

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  refine ⟨IntlLanguageTags.available,?_⟩
  cases profile <;> cases p <;> first
    | exact fresh ok
    | exact poison ok
    | exact checks ok
    | cases ok
end JsProof.Test262.IntlCanonicalReturn
