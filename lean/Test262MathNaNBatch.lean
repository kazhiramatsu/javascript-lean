import Test262MathNaNRows

/-!
Endpoints of the previous nested loops feed the next indexed write. No phase silently reinitializes the args array. Every conversion in the assembled observation list follows from the corresponding heap transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects
open MathGather (values)


def last (x : Number) (xs : Vector) := lastRow (x,x) (pairs xs)
def tailRows (x : Number) (xs : Vector) :=
  xs.map (fun y => (x,y)) ++ product xs (x::xs)
def lastPair (x : Number) (xs : Vector) := lastRow (x,x) (tailRows x xs)

structure Doubles (op : Operation) (x : Number) (xs : Vector) : Prop where
  emptyArray : Arrays.construct (some 0) [] = some (array [])
  start : Put [] 0 .nan [.nan]
  ab : Rows op .ab [.nan] (pairs (x::xs)) ((pairs (x::xs)).map Phase.ab.row)
    (Phase.ab.row (last x xs))
  next : Put (Phase.ab.row (last x xs)) 1 .nan [.nan,.nan]
  ba : Rows op .ba [.nan,.nan] (pairs (x::xs)) ((pairs (x::xs)).map Phase.ba.row)
    (Phase.ba.row (last x xs))

def middle (x : Number) (xs : Vector) :=
  Phase.bac.row (.nan,(lastPair x xs).2)
def finishSeed (x : Number) (xs : Vector) :=
  Phase.bca.row ((lastPair x xs).1,.nan)

structure Triples (g : Bool) (x : Number) (xs : Vector) : Prop where
  start : Put (Phase.ba.row (last x xs)) 0 .nan [.nan,.nan]
  abc : Rows (.extreme g) .abc [.nan,.nan] (product (x::xs) (x::xs))
    ((product (x::xs) (x::xs)).map Phase.abc.row) (Phase.abc.row (lastPair x xs))
  next : Put (Phase.abc.row (lastPair x xs)) 1 .nan (middle x xs)
  bac : Rows (.extreme g) .bac (middle x xs) (product (x::xs) (x::xs))
    ((product (x::xs) (x::xs)).map Phase.bac.row) (Phase.bac.row (lastPair x xs))
  finalWrite : Put (Phase.bac.row (lastPair x xs)) 2 .nan (finishSeed x xs)
  bca : Rows (.extreme g) .bca (finishSeed x xs) (product (x::xs) (x::xs))
    ((product (x::xs) (x::xs)).map Phase.bca.row) (Phase.bca.row (lastPair x xs))

def Batch (op : Operation) (x : Number) (xs : Vector) :=
  Doubles op x xs ∧ match op with
    | .angle => True
    | .extreme g => Success (.extreme g) [.nan] ∧ Triples g x xs

theorem doubles (op : Operation) (x : Number) (xs : Vector) : Doubles op x xs := by
  refine ⟨empty,rfl,rows (fun _ => rfl) .first (x,x) (pairs xs),rfl,?_⟩
  exact rows (p:=.ba) (fun _ => rfl) (.full (v:=(.nan,.nan))) (x,x) (pairs xs)

theorem triples (g : Bool) (x : Number) (xs : Vector) : Triples g x xs := by
  have yes (p : Phase) : Applies (.extreme g) p := fun h => by cases h
  exact ⟨rfl,rows (yes _) .third (x,x) (tailRows x xs),rfl,
    rows (yes .bac) .full (x,x) (tailRows x xs),rfl,
    rows (yes .bca) .full (x,x) (tailRows x xs)⟩

theorem batch (op : Operation) (x : Number) (xs : Vector) : Batch op x xs := by
  refine ⟨doubles op x xs,?_⟩
  cases op with
  | angle => trivial
  | extreme g =>
    exact ⟨fun _ ops h => MathGather.numeric_nan ops h [.nan] (.head _) g,triples g x xs⟩

theorem Doubles.success (q : Doubles op x xs) (m : ns ∈ pairLog (x::xs)) : Success op ns := by
  rcases List.mem_append.mp m with hit | hit
  · exact (q.ab.results hit).2
  · exact (q.ba.results hit).2

theorem Triples.success (q : Triples g x xs) (m : ns ∈ tripleLog (x::xs)) :
    Success (.extreme g) ns := by
  rcases List.mem_append.mp m with hit | hit
  · rcases List.mem_append.mp hit with first | second
    · exact (q.abc.results first).2
    · exact (q.bac.results second).2
  · exact (q.bca.results hit).2

theorem Batch.success (q : Batch op x xs) (m : ns ∈ log op (x::xs)) : Success op ns := by
  cases op with
  | angle => exact q.1.success m
  | extreme g =>
    rcases List.mem_append.mp m with hit | hit
    · rcases List.mem_append.mp hit with first | second
      · have eq := List.mem_singleton.mp first
        subst ns
        exact q.2.1
      · exact q.1.success second
    · exact Triples.success q.2.2 hit

end JsProof.Test262.MathNaN
