import FlowTemporalStringOptionSamples

/-!
Build unary and binary input declarations from their literals.
A binary pair is evaluated in declaration order even when the second
declaration becomes the receiver. Both allocations are fresh.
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

open TemporalPrecisionComposition (convert converted_iff)
open TemporalDeltaComposition (spawn spawn_iff after_create)

def construct (r : Realm) (src : TemporalConstruct.Input) : Code S (Point × ObjectId) :=
  match convert src with
  | none => .blocked "invalid string option receiver"
  | some a => (spawn r a).bind fun i => .done (a,i)

theorem construct_iff {src : TemporalConstruct.Input} :
    Flow.Runs sys (construct r src) w (a,i) t ↔ Converted src a ∧ Created r w a i t := by
  rw [construct]
  constructor
  · intro run
    cases h : convert src with
    | none => rw [h] at run; cases run
    | some pay =>
      rw [h] at run
      obtain ⟨_,_,made,done⟩ := Flow.Runs.bind_iff.mp run
      cases done
      exact ⟨converted_iff.mp h,spawn_iff.mp made⟩
  · rintro ⟨src,made⟩
    rw [converted_iff.mpr src]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,spawn_iff.mpr made,.done⟩

theorem separate (one : Created r w a i t) (two : Created r t b j v) : i ≠ j := by
  intro same
  have loaded := one.2.2.2.1
  rw [same,two.2.2.1] at loaded
  cases loaded

abbrev Arguments := Point × Option Point × ObjectId × List V

def second (r : Realm) (a : Point) (i : ObjectId) :
    TemporalStringOption.Test → Code S Arguments
  | .add src _ _ => (construct r src).bind fun (b,j) => .done (a,some b,i,[.object j])
  | .pair src first _ _ => (construct r src).bind fun (b,j) =>
    .done (choose first a b,some (choose first b a),if first then i else j,
      [.object (if first then j else i)])
  | _ => .done (a,none,i,[])

def prepare (r : Realm) (p : TemporalStringOption.Program) : Code S Arguments :=
  (construct r p.input).bind fun (a,i) => second r a i p.test

theorem prep_sound (ok : Flow.Runs sys (prepare r p) w (a,arg,i,args) t) :
    Setup r w p a arg i args t := by
  obtain ⟨⟨_,_⟩,_,made,tail⟩ := Flow.Runs.bind_iff.mp ok
  obtain ⟨init,left⟩ := construct_iff.mp made
  cases test : p.test with
  | add src sub exp =>
    rw [test] at tail
    obtain ⟨⟨_,_⟩,_,other,done⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨input,right⟩ := construct_iff.mp other
    cases done
    exact .add test init input left right (separate left right)
  | pair src first since xs =>
    rw [test] at tail
    obtain ⟨⟨_,_⟩,_,other,done⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨input,right⟩ := construct_iff.mp other
    cases done
    exact .pair test init input left right (separate left right)
  | change | round | display | period | total =>
    rw [test] at tail
    cases tail
    exact .single (by rw [test]; rfl) init left

theorem prepare_iff :
    Flow.Runs sys (prepare r p) w (a,arg,i,args) t ↔ Setup r w p a arg i args t := by
  refine ⟨prep_sound,?_⟩
  intro h
  rw [prepare,Flow.Runs.bind_iff]
  cases h with
  | single unary init made =>
    refine ⟨(_,_),_,construct_iff.mpr ⟨init,made⟩,?_⟩
    cases test : p.test <;> rw [test] at unary <;> first | exact .done | cases unary
  | add test init input left right _ | pair test init input left right _ =>
    refine ⟨(_,_),_,construct_iff.mpr ⟨init,left⟩,?_⟩
    rw [test]
    exact Flow.Runs.bind_iff.mpr ⟨(_,_),_,construct_iff.mpr ⟨input,right⟩,.done⟩

end JsProof.Test262.TemporalStringOptionComposition
