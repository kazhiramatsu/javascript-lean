import Test262DataViewShared


namespace JsProof.Objects.DataViews.Isolated
#print axioms JsProof.Objects.DataViews.Isolated.Clear.skipped
#print axioms JsProof.Objects.DataViews.Isolated.ReadsFrom.value
#print axioms JsProof.Objects.DataViews.Isolated.ReadsFrom.lift
#print axioms JsProof.Objects.DataViews.Isolated.replay_source
#print axioms JsProof.Objects.DataViews.Isolated.reads_iff
#print axioms JsProof.Objects.DataViews.Isolated.ReadsFrom.unique
#print axioms JsProof.Objects.DataViews.Isolated.coherent_replay
#print axioms JsProof.Objects.DataViews.Isolated.Coherent.word
end JsProof.Objects.DataViews.Isolated


namespace JsProof.Test262.DataViewShared
#print axioms JsProof.Test262.DataViewShared.buffer_identity
#print axioms JsProof.Test262.DataViewShared.verified_iff
#print axioms JsProof.Test262.DataViewShared.Verified.unique
#print axioms JsProof.Test262.DataViewShared.Verified.admissible
#print axioms JsProof.Test262.DataViewShared.Verified.read_source
#print axioms JsProof.Test262.DataViewShared.Verified.witness
#print axioms JsProof.Test262.DataViewShared.Verified.write
#print axioms JsProof.Test262.DataViewShared.Verified.failure
#print axioms JsProof.Test262.DataViewShared.pass_cut
end JsProof.Test262.DataViewShared
