import Test262TypedArrayConversion


namespace JsProof.Objects.TypedArrays
#print axioms JsProof.Objects.TypedArrays.Fixed.fits
#print axioms JsProof.Objects.TypedArrays.Fixed.validated
#print axioms JsProof.Objects.TypedArrays.Fixed.length
#print axioms JsProof.Objects.TypedArrays.Fixed.inside
#print axioms JsProof.Objects.TypedArrays.Fixed.out_of_range
#print axioms JsProof.Objects.TypedArrays.Fixed.setRead
#print axioms JsProof.Objects.TypedArrays.SetRead.outside
#print axioms JsProof.Objects.TypedArrays.SetRead.distinct
end JsProof.Objects.TypedArrays


namespace JsProof.Test262.TypedArrayConversion
#print axioms JsProof.Test262.TypedArrayConversion.signature
#print axioms JsProof.Test262.TypedArrayConversion.constructors
#print axioms JsProof.Test262.TypedArrayConversion.numeric
#print axioms JsProof.Test262.TypedArrayConversion.seed_nontrivial
#print axioms JsProof.Test262.TypedArrayConversion.seed_survives
#print axioms JsProof.Test262.TypedArrayConversion.Live.validated
#print axioms JsProof.Test262.TypedArrayConversion.Live.later
#print axioms JsProof.Test262.TypedArrayConversion.Live.fresh
#print axioms JsProof.Test262.TypedArrayConversion.ordinary
#print axioms JsProof.Test262.TypedArrayConversion.Live.write
#print axioms JsProof.Test262.TypedArrayConversion.Written.read
#print axioms JsProof.Test262.TypedArrayConversion.Written.distinct
#print axioms JsProof.Test262.TypedArrayConversion.int_shape
#print axioms JsProof.Test262.TypedArrayConversion.live_shared
#print axioms JsProof.Test262.TypedArrayConversion.through_float64
#print axioms JsProof.Test262.TypedArrayConversion.low_bits
#print axioms JsProof.Test262.TypedArrayConversion.narrow
#print axioms JsProof.Test262.TypedArrayConversion.through_int32
#print axioms JsProof.Test262.TypedArrayConversion.method
#print axioms JsProof.Test262.TypedArrayConversion.methods
#print axioms JsProof.Test262.TypedArrayConversion.species
#print axioms JsProof.Test262.TypedArrayConversion.value_descriptor
#print axioms JsProof.Test262.TypedArrayConversion.room
#print axioms JsProof.Test262.TypedArrayConversion.available
#print axioms JsProof.Test262.TypedArrayConversion.mutation
#print axioms JsProof.Test262.TypedArrayConversion.copy
#print axioms JsProof.Test262.TypedArrayConversion.via_float64
#print axioms JsProof.Test262.TypedArrayConversion.via_shared
#print axioms JsProof.Test262.TypedArrayConversion.mapped
#print axioms JsProof.Test262.TypedArrayConversion.active_byte
#print axioms JsProof.Test262.TypedArrayConversion.assertions
#print axioms JsProof.Test262.TypedArrayConversion.perform
#print axioms JsProof.Test262.TypedArrayConversion.verified_iff
#print axioms JsProof.Test262.TypedArrayConversion.Complete.step
#print axioms JsProof.Test262.TypedArrayConversion.Complete.suffix
#print axioms JsProof.Test262.TypedArrayConversion.Verified.executed
#print axioms JsProof.Test262.TypedArrayConversion.Verified.harness
#print axioms JsProof.Test262.TypedArrayConversion.Verified.counts
#print axioms JsProof.Test262.TypedArrayConversion.pass_cut
end JsProof.Test262.TypedArrayConversion


namespace JsProof.Test262.TypedArrayConversionScan
#print axioms JsProof.Test262.TypedArrayConversionScan.adjacent
#print axioms JsProof.Test262.TypedArrayConversionScan.first_width
#print axioms JsProof.Test262.TypedArrayConversionScan.second_offset
#print axioms JsProof.Test262.TypedArrayConversionScan.lex_stages
end JsProof.Test262.TypedArrayConversionScan
