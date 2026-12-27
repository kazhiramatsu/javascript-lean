import Test262StringPosition


namespace JsProof.Objects.Strings
#print axioms JsProof.Objects.Strings.natural_index
#print axioms JsProof.Objects.Strings.relative_index
#print axioms JsProof.Objects.Strings.bounded
#print axioms JsProof.Objects.Strings.off_end
#print axioms JsProof.Objects.Strings.unbounded
#print axioms JsProof.Objects.Strings.negative
#print axioms JsProof.Objects.Strings.absolute
#print axioms JsProof.Objects.Strings.one_unit
#print axioms JsProof.Objects.Strings.relative_unit
#print axioms JsProof.Objects.Strings.code_unit_exact
#print axioms JsProof.Objects.Strings.code_point
#print axioms JsProof.Objects.Strings.surrogate
#print axioms JsProof.Objects.Strings.Span.length
#print axioms JsProof.Objects.Strings.Span.units
#print axioms JsProof.Objects.Strings.Span.representable
#print axioms JsProof.Objects.Strings.Span.empty
#print axioms JsProof.Objects.Strings.Segment.bound_le
#print axioms JsProof.Objects.Strings.Segment.valid
#print axioms JsProof.Objects.Strings.Segment.representable
#print axioms JsProof.Objects.Strings.slice_reversed
#print axioms JsProof.Objects.Strings.substring_swaps
#print axioms JsProof.Objects.Strings.same_positive
#print axioms JsProof.Objects.Strings.negative_start
#print axioms JsProof.Objects.Strings.allowed_iff
#print axioms JsProof.Objects.Strings.coerce_iff
#print axioms JsProof.Objects.Strings.rendered
#print axioms JsProof.Objects.Strings.representable
#print axioms JsProof.Objects.Strings.symbol_errors
#print axioms JsProof.Objects.Strings.big_position
#print axioms JsProof.Objects.Strings.undefined_number
#print axioms JsProof.Objects.Strings.evaluated_iff
#print axioms JsProof.Objects.Strings.Executes.run
#print axioms JsProof.Objects.Strings.run_iff
#print axioms JsProof.Objects.Strings.deterministic
#print axioms JsProof.Objects.Strings.effects
#print axioms JsProof.Objects.Strings.require
#print axioms JsProof.Objects.Strings.ignored
#print axioms JsProof.Objects.Strings.undefined_end
#print axioms JsProof.Objects.Strings.receiver_throws
#print axioms JsProof.Objects.Strings.receiver_error
#print axioms JsProof.Objects.Strings.start_throws
#print axioms JsProof.Objects.Strings.start_error
#print axioms JsProof.Objects.Strings.end_throws
#print axioms JsProof.Objects.Strings.end_error
#print axioms JsProof.Objects.Strings.normal_ask_iff
#print axioms JsProof.Objects.Strings.Position.normal_iff
#print axioms JsProof.Objects.Strings.point_iff
#print axioms JsProof.Objects.Strings.open_span_iff
#print axioms JsProof.Objects.Strings.span_iff
end JsProof.Objects.Strings


namespace JsProof.Test262.StringScripts
#print axioms JsProof.Test262.StringScripts.arguments_iff
#print axioms JsProof.Test262.StringScripts.lookup_iff
#print axioms JsProof.Test262.StringScripts.incremented
#print axioms JsProof.Test262.StringScripts.abrupt_keeps_ticks
#print axioms JsProof.Test262.StringScripts.user_call
#print axioms JsProof.Test262.StringScripts.match_throws
#print axioms JsProof.Test262.StringScripts.match_present
#print axioms JsProof.Test262.StringScripts.observed
#print axioms JsProof.Test262.StringScripts.step_sound
#print axioms JsProof.Test262.StringScripts.runs
#print axioms JsProof.Test262.StringScripts.verified
end JsProof.Test262.StringScripts


namespace JsProof.Test262.StringScripts.Parser

end JsProof.Test262.StringScripts.Parser


namespace JsProof.Test262.StringPosition
#print axioms JsProof.Test262.StringPosition.listed
#print axioms JsProof.Test262.StringPosition.specified
#print axioms JsProof.Test262.StringPosition.verified
#print axioms JsProof.Test262.StringPosition.pass_cut
end JsProof.Test262.StringPosition
