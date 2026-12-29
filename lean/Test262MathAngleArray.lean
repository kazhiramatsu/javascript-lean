import Test262MathAngleSigned

/-!
The x table stores index two before index one. Its length becomes three while index one is still absent. Filling that hole changes creation order without changing length. The loop visits indices numerically, irrespective of insertion order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathAngle
open JsProof.Values JsProof.Objects
open MathNaN (array Put Own)


def field (i : Nat) (n : Number) : Key × Descriptor :=
  (Assign.indexKey i,.fresh (.primitive (.number n)))

def hole (a c : Number) : Object :=
  {prototype:=some 0,properties:=[(Assign.lengthKey,Arrays.lengthDesc 3 true),field 0 a,field 2 c]}

def full (a b c : Number) := (hole a c).put (Assign.indexKey 1) (.fresh (.primitive (.number b)))

def store (varyY : Bool) (a b c : Number) :=
  if varyY then array [a,b,c] else full a b c

structure Skipped (a b c : Number) : Prop where
  extend : Arrays.writeElement (array [a]) 1 true (Assign.indexKey 2) (.primitive (.number c))
    = (true,hole a c)
  absent : (hole a c).own (Assign.indexKey 1) = none
  length : Arrays.lengthOf (hole a c) = some (3,true)
  fill : Arrays.writeElement (hole a c) 3 true (Assign.indexKey 1) (.primitive (.number b))
    = (true,full a b c)
  order : (full a b c).creationOrder = [Assign.lengthKey,Assign.indexKey 0,
    Assign.indexKey 2,Assign.indexKey 1]

structure Built (varyY : Bool) (a b c : Number) : Prop where
  created : Arrays.construct (some 0) [] = some (array [])
  start : Put [] 0 a [a]
  sequential : varyY = true → Put [a] 1 b [a,b] ∧ Put [a,b] 2 c [a,b,c]
  sparse : varyY = false → Skipped a b c
  length : Arrays.lengthOf (store varyY a b c) = some (3,true)

theorem skipped (a b c : Number) : Skipped a b c := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem built (varyY : Bool) (a b c : Number) : Built varyY a b c := by
  exact ⟨MathNaN.empty,rfl,fun _ => ⟨rfl,rfl⟩,fun _ => skipped a b c,
    by cases varyY with
    | false => rfl
    | true => exact Arrays.build_length (some 0) ((MathGather.values [a,b,c]).map some) (n:=3) (by decide)⟩

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)
def world (o : Object) : Heap Unit := ⟨[{},o],()⟩
def Read (o : Object) (i : Nat) (n : Number) :=
  Get inert (world o) 1 (Assign.indexKey i) (.object 1) 2 (.normal (.primitive (.number n)),world o)

inductive Walk (o : Object) : Nat → List Number → Nat → Prop
  | done : Walk o 3 [] 3
  | step : i < 3 → Read o i n → Walk o (i+1) ns j → Walk o i (n::ns) j

theorem indexed (varyY : Bool) (a b c : Number) : Walk (store varyY a b c) 0 [a,b,c] 3 := by
  cases varyY <;>
    exact .step (by decide) (get_iff.mpr rfl)
      (.step (by decide) (get_iff.mpr rfl)
      (.step (by decide) (get_iff.mpr rfl) .done))

theorem Walk.deterministic (a : Walk o i xs j) (b : Walk o i ys k) : xs = ys ∧ j = k := by
  induction a generalizing ys k with
  | done =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | step h => exact False.elim (Nat.lt_irrefl 3 h)
  | step h one _ ih =>
    cases b with
    | done => exact False.elim (Nat.lt_irrefl 3 h)
    | step _ two rest =>
      have eq := Option.some.inj ((get_iff.mp one).symm.trans (get_iff.mp two))
      cases eq
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

end JsProof.Test262.MathAngle
