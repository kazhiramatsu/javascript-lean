import FlowClassStringConcatRetain

/-! Resolve concat and Function.prototype.call before evaluating arguments.
    Forward the raw first argument unchanged. A throw fixes the exact
    successful prefix and the point where text conversion stops. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringConcatEffect.EffectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect)
open StringCalls.Parser (datum)
open StringConcat (site callSite method initial)
open StringSplitOrder (ops Methods)
open StringSplitOrder.OrderFlow (methods models strings string_models)
open Values (Text Datum)

open StringMethodLoan.LoanFlow (resolve resolve_iff)
open StringCalls.ArgumentFlow (input)
open Strings.Require (supplied)

def forwardArgs (xs : List StringCalls.Input) : Code (List V) :=
  (resolve site (.object StringCalls.origin)).bind fun _ =>
    (resolve callSite site.value).bind fun _ =>
      Flow.Events.compile input xs

theorem forward_iff {xs h vs t} :
    Runs machine (forwardArgs xs) h vs t ↔ Forwarded h xs vs t := by
  rw [forwardArgs,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,rest⟩
    obtain ⟨_,v,second,args⟩ := Runs.bind_iff.mp rest
    exact ⟨u,v,resolve_iff.mp first,resolve_iff.mp second,StringCodes.CodesFlow.inputs_iff.mp args⟩
  rintro ⟨u,v,first,second,args⟩
  exact ⟨(),u,resolve_iff.mpr first,
    .bind (resolve_iff.mpr second) (StringCodes.CodesFlow.inputs_iff.mpr args)⟩

def invoke (ms : Methods) (vs : List V) :=
  Flow.TextRecipe.compile (strings ms) (ops ms)
    (method.recipe StringBuild.capacity (Strings.Require.receiver vs) (supplied vs))

theorem failed_iff {f : StringCoercion.Frame} {vs h err z log} :
    Runs machine (invoke f.methods vs) h ⟨.throwValue err,z,log⟩ z ↔ Failed f vs h err z log := by
  rw [invoke,Flow.TextRecipe.run_iff (string_models _)]
  constructor
  · rintro ⟨ran,_⟩
    obtain ⟨valid,stop⟩ := Strings.Build.stopped_iff.mp (Strings.Build.run_iff.mpr ran)
    exact ⟨ran,fun _ k => Strings.Require.resume valid k h,stop⟩
  exact fun failed => ⟨failed.1,rfl⟩

def handle (p : Forward) (msg : Text) : Code Unit :=
  .read fun z =>
    .write ((StringCast.Frame.mk z []).write p.binder (.primitive (.text msg))).heap <|
    .read fun env =>
      (expectTrue (decide (env.extra.read p.binder =
        some (.primitive (.text msg))))).bind fun _ =>
      (expectTrue (Harness.strict (.text msg) (.text p.expected))).bind fun _ =>
        .write z <| .read fun after =>
          expectTrue (decide (after.extra.read p.binder = none))

theorem handler_iff {p msg z t} :
    Runs machine (handle p msg) z () t ↔
      ((StringCast.Frame.mk z []).write p.binder (.primitive (.text msg))).heap.extra.read
        p.binder = some (.primitive (.text msg)) ∧
      Harness.strict (.text msg) (.text p.expected) = true ∧
      z.extra.read p.binder = none ∧ t = z := by
  rw [handle,Runs.read_iff,Runs.write_iff,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,test,rest⟩
    obtain ⟨a,rfl⟩ := (Confirms.test ..).run.mp test
    obtain ⟨_,_,seen,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨b,rfl⟩ := (Confirms.test ..).run.mp seen
    rw [Runs.write_iff,Runs.read_iff] at next
    obtain ⟨c,rfl⟩ := (Confirms.test ..).run.mp next
    exact ⟨of_decide_eq_true a,b,of_decide_eq_true c,rfl⟩
  rintro ⟨a,b,c,rfl⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨decide_eq_true a,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨b,rfl⟩)
      (.write (.read ((Confirms.test ..).run.mpr ⟨decide_eq_true c,rfl⟩)))⟩

end JsProof.Test262.StringConcatEffect.EffectFlow
