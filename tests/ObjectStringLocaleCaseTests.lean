import ObjectStringLocaleASCII
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

namespace JsProof.Objects.Strings.LocaleCase.Tests

theorem covered : admitted .lower [73] = true := by kernel_rfl

theorem unknown : admitted .lower [83,83] = false := by kernel_rfl

theorem opposite : admitted .upper (ascii "AB") = false := by kernel_rfl

theorem valid_reference : Observed reference := by
  refine ⟨rfl,?_⟩
  intro d s listed
  have h := (Bool.and_eq_true_iff.mp (accepted (checked d) listed)).2
  exact Casing.transform_iff.mpr (Casing.check_iff.mp h).2.1

theorem latin_i {host : Host} (ok : Observed host) (ops : Ops S) (h : Heap S) :
    execute host .lower ops h (.primitive (.text [73])) = some (.ok [105],h) := by
  apply Normal.runs _ ok.agrees
  obtain ⟨_,a,t,b⟩ := finite covered
  refine ⟨rfl,[73],.value (Conversion.Exotic.run_iff.mp rfl) ?_,a,covered,t,b⟩
  rfl

theorem wrong_mapping : ¬Observed ⟨"en-US",fun _ _ => [305]⟩ := by
  intro h
  have bad : [305] = [105] := h.agrees.rows .lower [73] covered
  cases bad

theorem another_locale : ¬Observed ⟨"tr",Casing.transform⟩ := by
  intro h
  have bad : ("tr" : String) = "en-US" := h.locale
  have impossible : 2 = 5 := congrArg String.utf8ByteSize bad
  cases impossible

theorem nullish_receiver (host : Host) (ops : Ops S) (h : Heap S) :
    execute host .upper ops h (.primitive .null) = some (.error .typeError,h) := rfl

#print axioms JsProof.Objects.Strings.LocaleCase.Tests.covered
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.unknown
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.opposite
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.valid_reference
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.latin_i
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.wrong_mapping
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.another_locale
#print axioms JsProof.Objects.Strings.LocaleCase.Tests.nullish_receiver

end JsProof.Objects.Strings.LocaleCase.Tests
