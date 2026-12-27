import Test262StringIteration


namespace JsProof.Objects.Strings.Iteration
#print axioms JsProof.Objects.Strings.Iteration.advances
#print axioms JsProof.Objects.Strings.Iteration.resume_iff
#print axioms JsProof.Objects.Strings.Iteration.Advances.unique
#print axioms JsProof.Objects.Strings.Iteration.Advances.suffix
#print axioms JsProof.Objects.Strings.Iteration.Advances.shorter
#print axioms JsProof.Objects.Strings.Iteration.Advances.stable
#print axioms JsProof.Objects.Strings.Iteration.drains
#print axioms JsProof.Objects.Strings.Iteration.Drains.exactText
#print axioms JsProof.Objects.Strings.Iteration.roundtrip
#print axioms JsProof.Objects.Strings.Iteration.creates_iff
#print axioms JsProof.Objects.Strings.Iteration.Creates.unique
#print axioms JsProof.Objects.Strings.Iteration.string_input
#print axioms JsProof.Objects.Strings.Iteration.thrown
end JsProof.Objects.Strings.Iteration


namespace JsProof.Objects.IteratorResult
#print axioms JsProof.Objects.IteratorResult.created
#print axioms JsProof.Objects.IteratorResult.Created.reads
#print axioms JsProof.Objects.IteratorResult.Created.distinct
end JsProof.Objects.IteratorResult


namespace JsProof.Test262.IteratorObjects
#print axioms JsProof.Test262.IteratorObjects.accepts_iff
#print axioms JsProof.Test262.IteratorObjects.child_unbranded
#print axioms JsProof.Test262.IteratorObjects.primitive_unbranded
#print axioms JsProof.Test262.IteratorObjects.symbol_unbranded
end JsProof.Test262.IteratorObjects


namespace JsProof.Test262.StringIteration
#print axioms JsProof.Test262.StringIteration.intrinsic
#print axioms JsProof.Test262.StringIteration.started
#print axioms JsProof.Test262.StringIteration.expected_value
#print axioms JsProof.Test262.StringIteration.returned
#print axioms JsProof.Test262.StringIteration.stepped
#print axioms JsProof.Test262.StringIteration.Step.same_receiver
#print axioms JsProof.Test262.StringIteration.Step.finished
#print axioms JsProof.Test262.StringIteration.executed
#print axioms JsProof.Test262.StringIteration.verified
#print axioms JsProof.Test262.StringIteration.pass_cut
end JsProof.Test262.StringIteration
