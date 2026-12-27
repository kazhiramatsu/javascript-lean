import Test262DataViewBytes


namespace JsProof.Objects.DataViews
#print axioms JsProof.Objects.DataViews.Span.stores
#print axioms JsProof.Objects.DataViews.Stores.unique
#print axioms JsProof.Objects.DataViews.pack_congr
#print axioms JsProof.Objects.DataViews.pack_bound
#print axioms JsProof.Objects.DataViews.Span.bounded
#print axioms JsProof.Objects.DataViews.Stores.framed
#print axioms JsProof.Objects.DataViews.pack_octets
#print axioms JsProof.Objects.DataViews.Stores.recovered
#print axioms JsProof.Objects.DataViews.Span.roundtrip
#print axioms JsProof.Objects.DataViews.integral_special
#print axioms JsProof.Objects.DataViews.integral_exact
#print axioms JsProof.Objects.DataViews.residue_bound
#print axioms JsProof.Objects.DataViews.residue_nat
#print axioms JsProof.Objects.DataViews.Format.from_residue
#print axioms JsProof.Objects.DataViews.Format.signed_interpret
#print axioms JsProof.Objects.DataViews.Format.unsigned_interpret
#print axioms JsProof.Objects.DataViews.Format.integer_exact
#print axioms JsProof.Objects.DataViews.Format.integer_read
#print axioms JsProof.Objects.DataViews.Stores.integer
#print axioms JsProof.Objects.DataViews.Span.integer_roundtrip
#print axioms JsProof.Objects.DataViews.expand_fields
#print axioms JsProof.Objects.DataViews.SmallFloat.shift_bound
#print axioms JsProof.Objects.DataViews.SmallFloat.sig_bound
#print axioms JsProof.Objects.DataViews.SmallFloat.fields
#print axioms JsProof.Objects.DataViews.SmallFloat.read_exact
#print axioms JsProof.Objects.DataViews.SmallFloat.read_nan
#print axioms JsProof.Objects.DataViews.SmallFloat.nearest
#print axioms JsProof.Objects.DataViews.SmallFloat.narrow_bound
#print axioms JsProof.Objects.DataViews.SmallFloat.extra_exact
#print axioms JsProof.Objects.DataViews.SmallFloat.narrow_exact
#print axioms JsProof.Objects.DataViews.SmallFloat.read_back
#print axioms JsProof.Objects.DataViews.SmallFloat.decode_join
#print axioms JsProof.Objects.DataViews.SmallFloat.exact_word
#print axioms JsProof.Objects.DataViews.SmallFloat.encoded_bound
#print axioms JsProof.Objects.DataViews.Format.float_bound
#print axioms JsProof.Objects.DataViews.Format.float_nan
#print axioms JsProof.Objects.DataViews.Format.binary64
#print axioms JsProof.Objects.DataViews.Format.encoded
#print axioms JsProof.Objects.DataViews.Format.decode_integral
#print axioms JsProof.Objects.DataViews.Access.updated
#print axioms JsProof.Objects.DataViews.Span.apart_iff
#print axioms JsProof.Objects.DataViews.canonical
#print axioms JsProof.Objects.DataViews.Admits.tail
#print axioms JsProof.Objects.DataViews.recorded
#print axioms JsProof.Objects.DataViews.clean_bytes
#print axioms JsProof.Objects.DataViews.recent_value
#print axioms JsProof.Objects.DataViews.inspect_exact
#print axioms JsProof.Objects.DataViews.inspect_unique
#print axioms JsProof.Objects.DataViews.inspect_fresh
end JsProof.Objects.DataViews


namespace JsProof.Test262.DataViewNumericScan
#print axioms JsProof.Test262.DataViewNumericScan.preserves
#print axioms JsProof.Test262.DataViewNumericScan.first_width
#print axioms JsProof.Test262.DataViewNumericScan.second_offset
#print axioms JsProof.Test262.DataViewNumericScan.lex_stages
end JsProof.Test262.DataViewNumericScan


namespace JsProof.Test262.DataViewBytes
#print axioms JsProof.Test262.DataViewBytes.order_object
#print axioms JsProof.Test262.DataViewBytes.hook_primitive
#print axioms JsProof.Test262.DataViewBytes.invoke_log
#print axioms JsProof.Test262.DataViewBytes.completed_iff
#print axioms JsProof.Test262.DataViewBytes.observed_iff
#print axioms JsProof.Test262.DataViewBytes.Observed.unique
#print axioms JsProof.Test262.DataViewBytes.accepts_same
#print axioms JsProof.Test262.DataViewBytes.alias_bounds
#print axioms JsProof.Test262.DataViewBytes.Observed.effects
#print axioms JsProof.Test262.DataViewBytes.Observed.no_write
#print axioms JsProof.Test262.DataViewBytes.Observed.store
#print axioms JsProof.Test262.DataViewBytes.step_iff
#print axioms JsProof.Test262.DataViewBytes.run_iff
#print axioms JsProof.Test262.DataViewBytes.Runs.unique
#print axioms JsProof.Test262.DataViewBytes.Runs.asserted
#print axioms JsProof.Test262.DataViewBytes.Runs.effects
#print axioms JsProof.Test262.DataViewBytes.Executed.final
#print axioms JsProof.Test262.DataViewBytes.Executed.includes
#print axioms JsProof.Test262.DataViewBytes.Executed.justified
#print axioms JsProof.Test262.DataViewBytes.Executed.valid
#print axioms JsProof.Test262.DataViewBytes.Executed.fragment
#print axioms JsProof.Test262.DataViewBytes.Executed.read_at
#print axioms JsProof.Test262.DataViewBytes.advance_append
#print axioms JsProof.Test262.DataViewBytes.Executed.write_at
#print axioms JsProof.Test262.DataViewBytes.Executed.failed_at
#print axioms JsProof.Test262.DataViewBytes.verified_iff
#print axioms JsProof.Test262.DataViewBytes.Verified.unique
#print axioms JsProof.Test262.DataViewBytes.Verified.committed
#print axioms JsProof.Test262.DataViewBytes.Verified.canonical
#print axioms JsProof.Test262.DataViewBytes.Verified.read_value
#print axioms JsProof.Test262.DataViewBytes.pass_cut
end JsProof.Test262.DataViewBytes
