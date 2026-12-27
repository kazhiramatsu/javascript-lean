import Test262TypedArrayDirectEffects


namespace JsProof.Test262.TypedArrayWrite
#print axioms JsProof.Test262.TypedArrayWrite.Mutation.record
#print axioms JsProof.Test262.TypedArrayWrite.Mutation.kept
#print axioms JsProof.Test262.TypedArrayWrite.Mutation.readback
#print axioms JsProof.Test262.TypedArrayWrite.disjoint
#print axioms JsProof.Test262.TypedArrayWrite.Mutation.other
#print axioms JsProof.Test262.TypedArrayWrite.Mutation.descriptor
#print axioms JsProof.Test262.TypedArrayWrite.Reaches.run
#print axioms JsProof.Test262.TypedArrayWrite.path_iff
#print axioms JsProof.Test262.TypedArrayWrite.Reaches.pad
#print axioms JsProof.Test262.TypedArrayWrite.send_iff
#print axioms JsProof.Test262.TypedArrayWrite.Sent.unique
#print axioms JsProof.Test262.TypedArrayWrite.no_conversion
#print axioms JsProof.Test262.TypedArrayWrite.SetAt.self
#print axioms JsProof.Test262.TypedArrayWrite.SetAt.no_effect
#print axioms JsProof.Test262.TypedArrayWrite.ElementWrite.effect
end JsProof.Test262.TypedArrayWrite


namespace JsProof.Test262.TypedArrayDirectWrite
#print axioms JsProof.Test262.TypedArrayDirectWrite.validated
#print axioms JsProof.Test262.TypedArrayDirectWrite.Recipient.reaches
#print axioms JsProof.Test262.TypedArrayDirectWrite.identity_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.Forward.run_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.validated_view
#print axioms JsProof.Test262.TypedArrayDirectWrite.tracked
#print axioms JsProof.Test262.TypedArrayDirectWrite.Growth.coerced
#print axioms JsProof.Test262.TypedArrayDirectWrite.Growth.post_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.Growth.run_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.classified
#print axioms JsProof.Test262.TypedArrayDirectWrite.Series.active
#print axioms JsProof.Test262.TypedArrayDirectWrite.Series.validated
#print axioms JsProof.Test262.TypedArrayDirectWrite.row_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.replay_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.Series.run_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.verified_iff
#print axioms JsProof.Test262.TypedArrayDirectWrite.pass_cut
#print axioms JsProof.Test262.TypedArrayDirectWrite.Forward.calls_exact
#print axioms JsProof.Test262.TypedArrayDirectWrite.Growth.lengths
end JsProof.Test262.TypedArrayDirectWrite
