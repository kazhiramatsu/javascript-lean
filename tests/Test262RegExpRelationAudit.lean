import Test262RegExpRelation


namespace JsProof.Objects.RegExpDispatch
#print axioms JsProof.Objects.RegExpDispatch.finish_never_reuses
#print axioms JsProof.Objects.RegExpDispatch.copy_never_reuses
#print axioms JsProof.Objects.RegExpDispatch.reuse_iff
#print axioms JsProof.Objects.RegExpDispatch.no_constructor_reuse
#print axioms JsProof.Objects.RegExpDispatch.reuse_result
end JsProof.Objects.RegExpDispatch


namespace JsProof.Test262.RegExpMark
#print axioms JsProof.Test262.RegExpMark.evaluated
#print axioms JsProof.Test262.RegExpMark.assigned
end JsProof.Test262.RegExpMark


namespace JsProof.Test262.RegExpMark.Parser
#print axioms JsProof.Test262.RegExpMark.Parser.joined
#print axioms JsProof.Test262.RegExpMark.Parser.separated
end JsProof.Test262.RegExpMark.Parser


namespace JsProof.Test262.RegExpRelation
#print axioms JsProof.Test262.RegExpRelation.created
#print axioms JsProof.Test262.RegExpRelation.began
#print axioms JsProof.Test262.RegExpRelation.finished
#print axioms JsProof.Test262.RegExpRelation.Finished.old
#print axioms JsProof.Test262.RegExpRelation.Finished.same
#print axioms JsProof.Test262.RegExpRelation.invoked
#print axioms JsProof.Test262.RegExpRelation.Invoked.reads
#print axioms JsProof.Test262.RegExpRelation.ran
#print axioms JsProof.Test262.RegExpRelation.Ran.retains
#print axioms JsProof.Test262.RegExpRelation.verified
#print axioms JsProof.Test262.RegExpRelation.pass_cut
end JsProof.Test262.RegExpRelation
