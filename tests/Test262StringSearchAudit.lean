import Test262StringSearch


namespace JsProof.Objects.Strings.Occurrence
#print axioms JsProof.Objects.Strings.Occurrence.test_iff
#print axioms JsProof.Objects.Strings.Occurrence.bounded
#print axioms JsProof.Objects.Strings.Occurrence.empty
#print axioms JsProof.Objects.Strings.Occurrence.length_le
#print axioms JsProof.Objects.Strings.Occurrence.forward_iff
#print axioms JsProof.Objects.Strings.Occurrence.backward_iff
#print axioms JsProof.Objects.Strings.Occurrence.forward_none
#print axioms JsProof.Objects.Strings.Occurrence.backward_none
#print axioms JsProof.Objects.Strings.Occurrence.first_iff
#print axioms JsProof.Objects.Strings.Occurrence.first_none
#print axioms JsProof.Objects.Strings.Occurrence.first_any
#print axioms JsProof.Objects.Strings.Occurrence.last_iff
#print axioms JsProof.Objects.Strings.Occurrence.last_none
#print axioms JsProof.Objects.Strings.Occurrence.first_empty
#print axioms JsProof.Objects.Strings.Occurrence.last_empty
#print axioms JsProof.Objects.Strings.Occurrence.exact_index
end JsProof.Objects.Strings.Occurrence


namespace JsProof.Objects.Strings
#print axioms JsProof.Objects.Strings.Search.clamp_le
#print axioms JsProof.Objects.Strings.Search.lastStart_valid
#print axioms JsProof.Objects.Strings.Search.last_nan
#print axioms JsProof.Objects.Strings.Search.nan
#print axioms JsProof.Objects.Strings.Search.matches_end
#print axioms JsProof.Objects.Strings.Search.ends_before
#print axioms JsProof.Objects.Strings.Search.matches_start
#print axioms JsProof.Objects.Strings.Search.matches_any
#print axioms JsProof.Objects.Strings.Search.matches_first
#print axioms JsProof.Objects.Strings.Search.matches_last
#print axioms JsProof.Objects.Strings.Search.empty_answers
end JsProof.Objects.Strings


namespace JsProof.Objects.Strings.Search
#print axioms JsProof.Objects.Strings.Search.require
#print axioms JsProof.Objects.Strings.Search.ignored
#print axioms JsProof.Objects.Strings.Search.skip_ends
#print axioms JsProof.Objects.Strings.Search.skip_starts
#print axioms JsProof.Objects.Strings.Search.bad_receiver
#print axioms JsProof.Objects.Strings.Search.bad_regexp
#print axioms JsProof.Objects.Strings.Search.reject_regexp
#print axioms JsProof.Objects.Strings.Search.indices_skip_regexp
#print axioms JsProof.Objects.Strings.Search.query_throws
#print axioms JsProof.Objects.Strings.Search.position_throws
#print axioms JsProof.Objects.Strings.Search.position_iff
#print axioms JsProof.Objects.Strings.Search.probe_iff
#print axioms JsProof.Objects.Strings.Search.normal_iff
end JsProof.Objects.Strings.Search


namespace JsProof.Test262.StringSearch
#print axioms JsProof.Test262.StringSearch.specified
#print axioms JsProof.Test262.StringSearch.compatible_sound
#print axioms JsProof.Test262.StringSearch.impossible
#print axioms JsProof.Test262.StringSearch.admitted
#print axioms JsProof.Test262.StringSearch.expanded
#print axioms JsProof.Test262.StringSearch.runs
#print axioms JsProof.Test262.StringSearch.verified
#print axioms JsProof.Test262.StringSearch.pass_cut
end JsProof.Test262.StringSearch
