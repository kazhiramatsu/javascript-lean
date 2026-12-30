import Test262TemporalConstructorInfinityCheck

/-!
Relate each projected map result in order to a concrete argument on the conversion heap. The zero-argument calendar factory yields the same primitive and every other projected reference is backed by an installed observer.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}

def reference (calendar : Bool) (index : Nat) (abstract concrete : V) (a : Arg) : Prop :=
  abstract = produced calendar index ∧
    match a with
    | .calendar => abstract = isoValue ∧ concrete = isoValue
    | .observer .. => (∃ i, abstract = .object i) ∧ ∃ j, concrete = .object j
    | .plain .. => False

inductive Relates (b : Bool) : Nat → List Arg → List V → List V → Prop where
  | done {n : Nat} : Relates b n [] [] []
  | next {n : Nat} {as : List Arg} {us vs : List V} {a : Arg} {u v : V} :
      reference b n u v a → Relates b (n+1) as us vs → Relates b n (a::as) (u::us) (v::vs)

def refs (b : Bool) (i n : Nat) :=
  (List.range' i n).map (produced b)

theorem output_refs (b : Bool) (n : Nat) : output b n = refs b 0 n := by
  rw [output,trace,List.map_map,refs,List.range_eq_range']
  rfl

theorem position (f : Family) (k : Nat) : isoAt f k = (cal f && k == 2) := rfl

theorem related (ok : placed f true k xs = true) (ready : Usable sym w xs vs) :
    Relates (cal f) k xs (refs (cal f) k xs.length) vs := by
  induction ready generalizing k with
  | done => exact .done
  | @next a v as tail head _ ih =>
    simp only [placed] at ok
    rw [Bool.and_eq_true] at ok
    have later := ih ok.2
    have first := ok.1
    have expand : refs (cal f) k (a::as).length =
        produced (cal f) k :: refs (cal f) (k+1) as.length := rfl
    rw [expand]
    refine .next ⟨rfl,?_⟩ later
    cases head with
    | plain => cases first
    | calendar =>
      change isoAt f k = true at first
      rw [position] at first
      exact ⟨by rw [produced,ite_eq_left first],rfl⟩
    | observer =>
      dsimp only at first
      rw [Bool.and_eq_true,Bool.and_eq_true,position] at first
      have no : (cal f && k == 2) ≠ true := by
        intro h
        rw [h] at first
        cases first.1.2
      exact ⟨⟨_,by rw [produced,ite_eq_right no]⟩,_,rfl⟩

theorem linked {expected} (ok : Accepted f true xs expected) (ready : Usable sym w xs vs) :
    Spread (cal f) xs.length ∧ Relates (cal f) 0 xs (output (cal f) xs.length) vs := by
  rw [output_refs]
  exact ⟨table ok.shape,related ok.layout.2.2 ready⟩

end JsProof.Test262.TemporalConstructorInfinity
