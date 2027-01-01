import FlowTemporalStringOptionDisplay

/-!
A successful expectation identifies the computed payload for each
single-input operation. Use the calendar operation, never its expected
fields, to obtain that payload.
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

open TemporalConstruct (Literal)
variable {extra : InputArg} {exp : Expected} {sub : Bool} {xs : List Literal} {field : Field}
  {view : TemporalRound.View} {target : TemporalRound.Expect}

def changedValue (a : Point) : InputArg → Option Payload
  | .utc => match a.payload with
    | .dateTime d t => some (.zonedUTC (d.utc t))
    | _ => none
  | .fields k n =>
    (Constrain.toCivil a.payload).bind
      (TemporalDefault.fields a.payload.family true (TemporalStringOption.record k n))

theorem change_of (ok : change p a extra exp = true) :
    ∃ v, changedValue a extra = some v ∧ Changed p a extra exp v := by
  obtain ⟨pre,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨early,policy⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨zone,offset⟩ := Bool.and_eq_true_iff.mp early
  have off := of_decide_eq_true offset
  cases extra with
  | utc =>
    dsimp only at test
    cases eq : a.payload <;> rw [eq] at test <;> try cases test
    rename_i d t
    obtain ⟨valid,h⟩ := Bool.and_eq_true_iff.mp test
    refine ⟨_,?_,zone,off,policy,.zone eq valid,TemporalStringOption.observed h⟩
    rw [changedValue,eq]
  | fields k n =>
    cases civil : Constrain.toCivil a.payload <;> rw [civil] at test
    · cases test
    rename_i c
    simp only [Option.any_some] at test
    cases hit : TemporalDefault.fields a.payload.family true (TemporalStringOption.record k n) c <;>
      rw [hit] at test
    · cases test
    refine ⟨_,?_,zone,off,policy,.fields civil (TemporalDefault.regulated hit),
      TemporalStringOption.observed test⟩
    rw [changedValue,civil,Option.bind_some,hit]

def sum (a b : Point) (sub : Bool) :=
  (TemporalStringOption.duration b).bind (Objects.Temporal.Add.compute a.payload sub)

theorem sum_of (ok : add p a b sub exp = true) :
    ∃ v, sum a b sub = some v ∧ Addition p a b sub exp v := by
  obtain ⟨pre,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨iso,args⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨x,y,policy⟩ := of_decide_eq_true args
  cases source : TemporalStringOption.duration b <;> rw [source] at test
  · cases test
  rename_i d
  rw [Option.any_some] at test
  cases hit : Objects.Temporal.Add.compute a.payload sub d <;> rw [hit] at test
  · cases test
  exact ⟨_,by rw [sum,source,Option.bind_some,hit],iso,⟨x,y⟩,policy,
    ⟨d,payload source,Objects.Temporal.Add.computed hit⟩,TemporalStringOption.observed test⟩

theorem round_of (ok : TemporalRound.test a view m ⟨u,target⟩ = true) :
    ∃ v, TemporalRound.evaluate a m u = some v ∧
      TemporalRound.Result a m u v ∧ TemporalRound.Observed view v target := by
  obtain ⟨opts,hit⟩ := Bool.and_eq_true_iff.mp ok
  dsimp only at hit
  cases eq : TemporalRound.evaluate a m u <;> rw [eq] at hit
  · cases hit
  have run := eq
  obtain ⟨_,name,rest⟩ := GeneratorMeta.unpack run
  obtain ⟨_,ran,rest⟩ := GeneratorMeta.unpack rest
  obtain ⟨_,good,endValue⟩ := GeneratorMeta.unpack rest
  cases endValue
  exact ⟨_,rfl,⟨opts,⟨_,name,Rounding.computed ran⟩,GeneratorMeta.guarded good⟩,
    TemporalRound.observed hit⟩

end JsProof.Test262.TemporalStringOptionComposition
