import Test262StringObserver


namespace JsProof.Objects.Conversion
#print axioms JsProof.Objects.Conversion.finish_heap
#print axioms JsProof.Objects.Conversion.Tracks.attempt
#print axioms JsProof.Objects.Conversion.Tracks.ordinary
#print axioms JsProof.Objects.Conversion.Tracks.object
#print axioms JsProof.Objects.Conversion.Tracks.conversion
end JsProof.Objects.Conversion


namespace JsProof.Objects.Strings
#print axioms JsProof.Objects.Strings.Tracks.coerced
#print axioms JsProof.Objects.Strings.Tracks.evaluated
#print axioms JsProof.Objects.Strings.Tracks.history
#print axioms JsProof.Objects.Strings.Tracks.execution
#print axioms JsProof.Objects.Strings.Tracks.build
end JsProof.Objects.Strings


namespace JsProof.Test262.StringObserver
#print axioms JsProof.Test262.StringObserver.History.frame
#print axioms JsProof.Test262.StringObserver.History.join
#print axioms JsProof.Test262.StringObserver.looked
#print axioms JsProof.Test262.StringObserver.invoked
#print axioms JsProof.Test262.StringObserver.tracks
#print axioms JsProof.Test262.StringObserver.installed
#print axioms JsProof.Test262.StringObserver.closed
#print axioms JsProof.Test262.StringObserver.created_log
#print axioms JsProof.Test262.StringObserver.setup_log
#print axioms JsProof.Test262.StringObserver.computed
#print axioms JsProof.Test262.StringObserver.verified
#print axioms JsProof.Test262.StringObserver.pass_cut
end JsProof.Test262.StringObserver
