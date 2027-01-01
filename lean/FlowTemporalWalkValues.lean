import FlowTemporalTypesSamples

/-!
Array traversal with a callback. The callback receives the actual loaded
value. The source's expected sequence bounds the structural recursion,
and the length is re-read at each iteration including the terminal one.
The equivalence allows a different callback precondition at each site
as long as the required entry heap fragment is preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWalk
open Objects Objects.Temporal TemporalTypes
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff slot load load_iff)
open TemporalInvalidComposition (test_step read_step)
open GeneratorMeta (V)
open Flow (Runs)
open Assign (indexKey lengthKey)
variable {S : Type} {sys : Machine S} {w u z base : World S}
  {a n pos : Nat} {vs : List V} {action : V → Code S Unit} {rel : Action S}
  {r : TemporalInvalid.Realm}

def walk (action : V → Code S Unit) (a n : Nat) : Nat → List V → Code S Unit
  | pos,[] =>
    seq (slot a lengthKey (.primitive (.number (.ofNat n)))) (ensure (decide (pos = n)))
  | pos,x::xs =>
    seq (slot a lengthKey (.primitive (.number (.ofNat n)))) <|
    seq (ensure (decide (pos < n))) <|
    (load a (indexKey pos)).bind fun actual =>
      seq (ensure (decide (actual = x))) <| seq (action actual) (walk action a n (pos+1) xs)

theorem walk_iff (step : ∀ {x w t}, base.extendsHeap w →
    (Runs sys (action x) w () t ↔ rel x w t))
    (frame : ∀ {x w t}, rel x w t → w.extendsHeap t) (start : base.extendsHeap w) :
    Runs sys (walk action a n pos vs) w () z ↔ Walk rel a n w pos vs z := by
  induction vs generalizing w pos with
  | nil =>
    rw [walk,read_step,ensure_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨length,rfl,rfl⟩; exact .done length
    · intro h; cases h with | done length => exact ⟨length,rfl,rfl⟩
  | cons x xs ih =>
    rw [walk,read_step,test_step,decide_eq_true_eq,Runs.bind_iff]
    constructor
    · rintro ⟨length,within,_,_,read,tail⟩
      obtain ⟨seen,rfl⟩ := load_iff.mp read
      rw [test_step,decide_eq_true_eq] at tail
      obtain ⟨rfl,rest⟩ := tail
      obtain ⟨_,body,finish⟩ := seq_iff.mp rest
      have called := (step start).mp body
      exact .more length within seen called ((ih (World.append start (frame called))).mp finish)
    · intro h
      cases h with
      | more length within seen called rest =>
        exact ⟨length,within,_,_,load_iff.mpr ⟨seen,rfl⟩,
          test_step.mpr ⟨decide_eq_true rfl,seq_iff.mpr
            ⟨_,(step start).mpr called,(ih (World.append start (frame called))).mpr rest⟩⟩⟩

theorem walk_frame (frame : ∀ {x w t}, rel x w t → w.extendsHeap t)
    (h : Walk rel a n w pos vs z) : w.extendsHeap z := by
  induction h with
  | done => exact World.unchanged _
  | more _ _ _ body _ tail => exact World.append (frame body) tail

theorem literal_frame (h : Literal r w vs a u) : w.extendsHeap u := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact World.push_preserves _ _ _

def over (r : TemporalInvalid.Realm) (action : V → Code S Unit) (vs : List V) : Code S Unit :=
  (TemporalTypesComposition.array r vs).bind fun a => walk action a vs.length 0 vs

theorem over_iff (step : ∀ {x u t}, w.extendsHeap u →
    (Runs sys (action x) u () t ↔ rel x u t))
    (frame : ∀ {x u t}, rel x u t → u.extendsHeap t) :
    Runs sys (over r action vs) w () z ↔
    ∃ a u, Literal r w vs a u ∧ Walk rel a vs.length u 0 vs z := by
  rw [over,Runs.bind_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [TemporalTypesComposition.array_iff]
  exact and_congr_right fun arr => walk_iff step frame (literal_frame arr)

end JsProof.Test262.TemporalWalk
