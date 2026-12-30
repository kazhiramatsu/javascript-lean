import Test262RegExpMatchDepthPattern

/-! Build the outer array and its nested arrays in source order. In the
expected list an identifier undefined contributes a present property.
The only global read involved is the immutable binding for undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (factory)
open RegExpIndexView (absentName)
open RegExpMatch (Lookup)

abbrev Expected := List (Option (Nat × Nat))

def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def cells : Expected → Arrays.Contents
  | [] => .empty
  | none :: tail => .item .undef (cells tail)
  | some (a,b) :: tail => .nested (.item (num a) (.item (num b) .empty)) (cells tail)

def initial := RegExpReferences.initial

theorem global : absentName.Read initial := RegExpReferences.global_undefined

theorem selected (s : Text) : StringPattern.Selected .matching initial (RegExpTemplate.text s)
    initial := RegExpDirectional.lookup_ok rfl

def expected (entries : Expected) := factory.create initial (cells entries)

theorem created (ok : expected entries = some (i,t)) :
    absentName.Read initial ∧ Arrays.Creates factory initial (cells entries) i t :=
  ⟨global, Arrays.create_iff.mp ok⟩

def aligned (h : World) (a b : ObjectId) (k : Key) (n : Nat) :=
  (Lookup.mk a k (num n)).check h && (Lookup.mk b k (num n)).check h

def Aligned (h : World) (a b : ObjectId) (k : Key) (n : Nat) :=
  (Lookup.mk a k (num n)).Read h ∧ (Lookup.mk b k (num n)).Read h ∧
    (Values.Number.ofNat n).strictEqual (.ofNat n) = true

theorem aligned_ok (ok : aligned h a b k n = true) : Aligned h a b k n := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Lookup.read l,Lookup.read r,
    (Values.Number.strictEqual_self _).mpr (Values.Number.natural_not_nan n)⟩


end JsProof.Test262.RegExpMatchDepth
