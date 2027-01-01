import FlowSpecs
import Test262Reflexivity

/-! Malformed strict numeric tokens remain whole and fail before evaluation. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.NumeralBadTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem numeral_reject_1 :
    observe "function go(){return 01}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_2 :
    observe "function go(){return 08}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_3 :
    observe "function go(){return 00.1}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_4 :
    observe "function go(){return 09E1}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_5 :
    observe "function go(){return 0_0}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_6 :
    observe "function go(){return 00n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_7 :
    observe "function go(){return 01n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_8 :
    observe "function go(){return 1.0n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_9 :
    observe "function go(){return .5n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_10 :
    observe "function go(){return 1e2n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_11 :
    observe "function go(){return 0x}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_12 :
    observe "function go(){return 0o}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_13 :
    observe "function go(){return 0b}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_14 :
    observe "function go(){return 0x_n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_15 :
    observe "function go(){return 0x_F}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_16 :
    observe "function go(){return 0b1_}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_17 :
    observe "function go(){return 0B2}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_18 :
    observe "function go(){return 0o8}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_19 :
    observe "function go(){return 0xg}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_20 :
    observe "function go(){return 0x1g}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_21 :
    observe "function go(){return 1__2}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_22 :
    observe "function go(){return 1_.2}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_23 :
    observe "function go(){return 1._2}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_24 :
    observe "function go(){return 1_e3}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_25 :
    observe "function go(){return 1e_2}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_26 :
    observe "function go(){return 1e-_1}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_27 :
    observe "function go(){return 1_e-1}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_28 :
    observe "function go(){return 1e}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_29 :
    observe "function go(){return 1E+}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_30 :
    observe "function go(){return 1n_}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_31 :
    observe "function go(){return 1n4}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_32 :
    observe "function go(){return 0b_0n}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_33 :
    observe "function go(){return 0x0n0}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_34 :
    observe "function go(){return 0o123e1}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_35 :
    observe "function go(){return 1..2}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_36 :
    observe "function go(){return 1.2.3}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_37 :
    observe "function go(){return 1.foo}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_38 :
    observe "function go(){return 42nn}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_39 :
    observe "function go(){return 2N}" =
      .parsedError := by kernel_rfl

theorem numeral_reject_40 :
    observe "function go(){return 3$4}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.NumeralBadTests

#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_1
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_2
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_3
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_4
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_5
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_6
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_7
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_8
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_9
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_10
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_11
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_12
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_13
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_14
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_15
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_16
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_17
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_18
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_19
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_20
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_21
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_22
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_23
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_24
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_25
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_26
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_27
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_28
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_29
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_30
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_31
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_32
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_33
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_34
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_35
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_36
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_37
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_38
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_39
#print axioms JsProof.Flow.NumeralBadTests.numeral_reject_40
