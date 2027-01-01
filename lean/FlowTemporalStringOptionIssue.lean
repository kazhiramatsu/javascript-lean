import FlowTemporalStringOptionDuration

/-!
Compute the return value from inputs, method and selection flags.
All expected arguments are ignored during production. The script's
two independent checks, one for arithmetic and one for slots and
effects, must still succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

open TemporalConstruct (Input)

def produce (p : TemporalStringOption.Program) (m : Mode) (u : Text) (a : Point) :
    TemporalStringOption.Test → Option TemporalStringOption.Output
  | .change extra _ => (changedValue a extra).map fun v => .point ⟨v,0⟩
  | .round .. => (TemporalRound.evaluate a m u).map fun v => .point ⟨v,a.offset⟩
  | .add input sub _ => do
    let b ← TemporalRound.prepare input
    return .point ⟨← sum a b sub,0⟩
  | .display _ => (displayText p m a.payload).map .text
  | .period _ => (rounded p.bag.field m u a).map fun d => .point ⟨.duration d,0⟩
  | .total _ => (totalValue a u).map .integer
  | .pair input first since _ => do
    let b ← TemporalRound.prepare input
    let d ← difference p.bag.field since m (choose first a b) (choose first b a) u
    return .point ⟨.duration d,0⟩

theorem production (init : Converted p.input a)
    (ok : TemporalStringOption.compare p m u a p.test = true) :
    ∃ out start arg, produce p m u a p.test = some out ∧ Computes p m u start arg out := by
  cases shape : p.test with
  | change extra exp =>
    rw [shape,TemporalStringOption.compare] at ok
    obtain ⟨_,got,h⟩ := change_of ok
    exact ⟨_,_,_,by rw [produce,got]; rfl,.change shape init h⟩
  | add src sub exp =>
    rw [shape,TemporalStringOption.compare] at ok
    cases other : TemporalRound.prepare src <;> rw [other] at ok
    · cases ok
    rw [Option.any_some] at ok
    obtain ⟨_,got,h⟩ := sum_of ok
    refine ⟨_,_,_,?_,.add shape init (TemporalRound.converted other) h⟩
    simp only [produce,other,Bind.bind,Option.bind_some,got]
    rfl
  | display x =>
    rw [shape,TemporalStringOption.compare,display] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨iso,off⟩,allowed⟩,printed⟩ := ok
    exact ⟨_,_,_,by rw [produce,display_of printed]; rfl,
      .display shape init iso off allowed (Render.checked printed)⟩
  | period xs =>
    rw [shape,TemporalStringOption.compare] at ok
    obtain ⟨_,got,h,safe⟩ := rounded_of ok
    exact ⟨_,_,_,by rw [produce,got]; rfl,.period shape init h safe⟩
  | total z =>
    rw [shape,TemporalStringOption.compare] at ok
    have proof := totalResult ok
    exact ⟨_,_,_,by rw [produce,total_of proof]; rfl,.total shape init proof⟩
  | round view exp =>
    rw [shape,TemporalStringOption.compare] at ok
    obtain ⟨_,got,h,obs⟩ := round_of ok
    exact ⟨_,_,_,by rw [produce,got]; rfl,.round shape init h obs⟩
  | pair src first since xs =>
    rw [shape,TemporalStringOption.compare] at ok
    cases other : TemporalRound.prepare src <;> rw [other] at ok
    · cases ok
    obtain ⟨same,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨az,bz,fam⟩ := of_decide_eq_true same
    rename_i b
    have valid : (choose first b a).payload.valid = true := by
      cases first
      · exact init.valid
      · exact (TemporalRound.converted other).valid
    obtain ⟨_,got,h⟩ := difference_of valid test
    refine ⟨_,_,_,?_,.pair shape init (TemporalRound.converted other) az bz fam h⟩
    simp only [produce,other,Bind.bind,Option.bind_some,got]
    rfl

end JsProof.Test262.TemporalStringOptionComposition
