import Test262IntlDateStringRealm

/-!
Single and paired ordinary Date objects in the same heap. Read both millisecond slots via the inherited number hint and valueOf. The formatter and Date slot projections use their own identities. Matching values in two different slots do not turn them into the same receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCollapse
open Values Objects


open IntlDateString (initial isMethod callback)
open IntlDateKind (primitive numericGet brand)
open Intl.Endpoints (Converted)
open Dates (World Epoch)

def first (parts : Bool) (a : Int) :=
  Intl.DateString.fresh (initial parts) 13 (.finite a)
def both (parts : Bool) (a b : Int) :=
  Intl.DateString.fresh (first parts a) 13 (.finite b)
def hooks (w : World Nat) : Strings.Ops Nat :=
  ⟨⟨fun _ => none,fun _ => none,NumericText.toNumber⟩,⟨numericGet,isMethod,callback w⟩,
    primitive,fun _ _ => none⟩

def Measured (w : World Nat) (i : ObjectId) (n : Int) :=
  w.internal i = some (.finite n) ∧
  ∀ parts, Converted (Intl.DateClip.method parts) (hooks w) w.heap (.object i)
    (.normal (.instant (Number.ofInt n)),w.heap)

structure Pair (w : World Nat) (a b : Int) : Prop where
  first : Measured w 16 a
  second : Measured w 17 b

theorem singleton (parts a) : Measured (first parts a) 16 a := by
  refine ⟨rfl,?_⟩
  intro kind
  cases kind <;> exact Strings.coerce_iff.mp rfl

theorem measured (parts a b) : Pair (both parts a b) a b := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  all_goals intro kind;cases kind <;> exact Strings.coerce_iff.mp rfl

def Single (w : World Nat) (i : ObjectId) (x : Int) : Prop :=
  Intl.DateClip.single brand 11 (hooks w) 12 w.heap (.object i) = some (.normal (x,none),w.heap)

def Range (parts : Bool) (w : World Nat) (i j : ObjectId) (x y : Int) : Prop :=
  Intl.DateClip.pair brand 11 (hooks w) 12 w.heap (.object i) (.object j) parts =
    some (.normal (x,some y),w.heap)

variable {w : World Nat} {i j : ObjectId} {x y : Int}

theorem single (valid : (Epoch.finite x).Valid) (read : Measured w i x) : Single w i x := by
  rw [Single,Intl.DateClip.single,Intl.DateInput.ready (by rfl : brand 11 Intl.Service.dateTime.name = true)]
  rw [Intl.DateInput.conversion (by intro h;cases h) (read.2 false)]
  dsimp only [Outcome.bind]
  rw [Intl.DateInput.finish,Intl.Endpoints.Measure.bad,Dates.TimeClip.exact valid]
  change some (Intl.DateClip.result 12 w.heap (Intl.DateClip.clipped
    (Dates.TimeClip.run (.ofInt x)) none)) = _
  rw [Dates.TimeClip.exact valid];rfl

theorem range (parts : Bool) (a : (Epoch.finite x).Valid) (b : (Epoch.finite y).Valid)
    (l : Measured w i x) (r : Measured w j y) : Range parts w i j x y := by
  have slot : brand 11 Intl.Service.dateTime.name = true := rfl
  rw [Range,Intl.DateClip.pair,Intl.DateString.ordered slot
    (x:=.object i) (y:=.object j) rfl (l.2 parts) (r.2 parts)]
  have left := Dates.TimeClip.exact a
  have right := Dates.TimeClip.exact b
  rw [Intl.Endpoints.finish,Intl.Endpoints.Measure.bad,Intl.Endpoints.Measure.bad,left,right]
  change some (Intl.DateClip.result 12 w.heap (Intl.DateClip.clipped
    (Dates.TimeClip.run (.ofInt x)) (some (Dates.TimeClip.run (.ofInt y))))) = _
  rw [left,right]; rfl

end JsProof.Test262.IntlDateCollapse
