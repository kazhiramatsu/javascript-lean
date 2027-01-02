import FlowClassStringTrimLoan

/-! A successful call to the first ordinary method fixes the text used by trim. This argument also handles arbitrary arguments and error objects without assuming the tag text is representable. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrim.TrimFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)

variable {ops : Ops State} {h t : World} {i fn : ObjectId} {s expected : Text}

def First (ops : Ops State) (h : World) (i fn : ObjectId) (s : Text) (t : World) :=
  ∃ a b, ops.conversion.get h i (.symbol ops.toPrimitive) = some (.normal .undef,a) ∧
    ops.conversion.get a i Conversion.toStringKey = some (.normal (.object fn),b) ∧
    ops.conversion.callable b (.object fn) = true ∧
    ops.conversion.call b (.object fn) (.object i) [] = some (.normal (.primitive (.text s)),t)

theorem first_primitive (ok : First ops h i fn s t) :
    Conversion.Exotic.run ops.conversion ops.toPrimitive h (some .string) (.object i) =
      some (.normal (.primitive (.text s)),t) := by
  obtain ⟨_,_,mask,get,fn,body⟩ := ok
  apply Conversion.Exotic.run_iff.mpr
  apply Conversion.Exotic.FromObject.fallback mask rfl
  exact Conversion.Ordinary.immediate (Conversion.Attempts.called get fn body)

theorem first_text {r} (first : First ops h i fn s t)
    (seen : toText ops h (.object i) = some (.normal r,t)) : s = r := by
  rw [toText,coerce,first_primitive first] at seen
  change (ops.codec.asText (.primitive (.text s))).map (fun c => (c,t)) =
    some (.normal r,t) at seen
  rw [Codec.asText,Codec.render] at seen
  dsimp only [Option.bind_eq_bind,Option.bind_some] at seen
  cases ok : allowed s <;> rw [ok] at seen <;> cases seen
  rfl

end JsProof.Test262.StringTrim.TrimFlow
