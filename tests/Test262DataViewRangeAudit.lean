import Test262DataViewRange


namespace JsProof.Objects.DataViews
#print axioms JsProof.Objects.DataViews.toIndex_iff
#print axioms JsProof.Objects.DataViews.index_natural
#print axioms JsProof.Objects.DataViews.index_limit
#print axioms JsProof.Objects.DataViews.index_negative
#print axioms JsProof.Objects.DataViews.index_special
#print axioms JsProof.Objects.DataViews.pack_zero
#print axioms JsProof.Objects.DataViews.fresh_read
#print axioms JsProof.Objects.DataViews.no_store
end JsProof.Objects.DataViews


namespace JsProof.Test262.DataViewScan
#print axioms JsProof.Test262.DataViewScan.arrow
#print axioms JsProof.Test262.DataViewScan.first_width
#print axioms JsProof.Test262.DataViewScan.second_offset
#print axioms JsProof.Test262.DataViewScan.lex_stages
end JsProof.Test262.DataViewScan


namespace JsProof.Test262.DataViewRange
#print axioms JsProof.Test262.DataViewRange.detached_once
#print axioms JsProof.Test262.DataViewRange.other_buffer
#print axioms JsProof.Test262.DataViewRange.poison_value
#print axioms JsProof.Test262.DataViewRange.poison_fresh
#print axioms JsProof.Test262.DataViewRange.symbol_conversion
#print axioms JsProof.Test262.DataViewRange.numeric_domains
#print axioms JsProof.Test262.DataViewRange.ignored_value
#print axioms JsProof.Test262.DataViewRange.same_iff
#print axioms JsProof.Test262.DataViewRange.observed_iff
#print axioms JsProof.Test262.DataViewRange.Observed.no_write
#print axioms JsProof.Test262.DataViewRange.Observed.method
#print axioms JsProof.Test262.DataViewRange.step_iff
#print axioms JsProof.Test262.DataViewRange.run_iff
#print axioms JsProof.Test262.DataViewRange.Runs.unique
#print axioms JsProof.Test262.DataViewRange.Runs.count
#print axioms JsProof.Test262.DataViewRange.Runs.observed
#print axioms JsProof.Test262.DataViewRange.Runs.no_write
#print axioms JsProof.Test262.DataViewRange.Runs.uniform
#print axioms JsProof.Test262.DataViewRange.verified_iff
#print axioms JsProof.Test262.DataViewRange.Verified.required
#print axioms JsProof.Test262.DataViewRange.Verified.local_only
#print axioms JsProof.Test262.DataViewRange.pass_with_cut
#print axioms JsProof.Test262.DataViewRange.pass_cut
end JsProof.Test262.DataViewRange
