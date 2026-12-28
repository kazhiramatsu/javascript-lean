import Test262RegExpWordIterator


namespace JsProof.Objects.Strings.WordPattern
#print axioms JsProof.Objects.Strings.WordPattern.word_iff
#print axioms JsProof.Objects.Strings.WordPattern.At.unique
#print axioms JsProof.Objects.Strings.WordPattern.At.bound
#print axioms JsProof.Objects.Strings.WordPattern.tail
#print axioms JsProof.Objects.Strings.WordPattern.correct
#print axioms JsProof.Objects.Strings.WordPattern.First.unique
#print axioms JsProof.Objects.Strings.WordPattern.scan_iff
#print axioms JsProof.Objects.Strings.WordPattern.missing_iff
#print axioms JsProof.Objects.Strings.WordPattern.initial
#print axioms JsProof.Objects.Strings.WordPattern.resumed
#print axioms JsProof.Objects.Strings.WordPattern.resume_iff
#print axioms JsProof.Objects.Strings.WordPattern.Step.stable
#print axioms JsProof.Objects.Strings.WordPattern.Step.confirmed
#print axioms JsProof.Objects.Strings.WordPattern.Step.ended
#print axioms JsProof.Objects.Strings.WordPattern.validate_iff
#print axioms JsProof.Objects.Strings.WordPattern.Complete.unique
#print axioms JsProof.Objects.Strings.WordPattern.finite
#print axioms JsProof.Objects.Strings.WordPattern.exactly_one
end JsProof.Objects.Strings.WordPattern


namespace JsProof.Test262.RegExpWord
#print axioms JsProof.Test262.RegExpWord.Live.allocated
#print axioms JsProof.Test262.RegExpWord.Live.method
#print axioms JsProof.Test262.RegExpWord.Live.reads
#print axioms JsProof.Test262.RegExpWord.Live.update
#print axioms JsProof.Test262.RegExpWord.Live.same
#print axioms JsProof.Test262.RegExpWord.Live.updated
#print axioms JsProof.Test262.RegExpWord.read_match
#print axioms JsProof.Test262.RegExpWord.reply
#print axioms JsProof.Test262.RegExpWord.yielded
#print axioms JsProof.Test262.RegExpWord.character
#print axioms JsProof.Test262.RegExpWord.consulted
#print axioms JsProof.Test262.RegExpWord.delivered
#print axioms JsProof.Test262.RegExpWord.applied
#print axioms JsProof.Test262.RegExpWord.valid_index
#print axioms JsProof.Test262.RegExpWord.compare
#print axioms JsProof.Test262.RegExpWord.Compared.exact
#print axioms JsProof.Test262.RegExpWord.compare_iff
#print axioms JsProof.Test262.RegExpWord.repeated
#print axioms JsProof.Test262.RegExpWord.started
#print axioms JsProof.Test262.RegExpWord.repeated_iff
end JsProof.Test262.RegExpWord


namespace JsProof.Test262.RegExpWordIterator
#print axioms JsProof.Test262.RegExpWordIterator.verified
#print axioms JsProof.Test262.RegExpWordIterator.pass_cut
end JsProof.Test262.RegExpWordIterator


namespace JsProof.Test262.RegExpWordScan
#print axioms JsProof.Test262.RegExpWordScan.global_word
#print axioms JsProof.Test262.RegExpWordScan.second_flag
#print axioms JsProof.Test262.RegExpWordScan.first_width
#print axioms JsProof.Test262.RegExpWordScan.second_offset
#print axioms JsProof.Test262.RegExpWordScan.lex_stages
end JsProof.Test262.RegExpWordScan


namespace JsProof.Test262.RegExpWord.Parser

end JsProof.Test262.RegExpWord.Parser
