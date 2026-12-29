import Test262JSONRawWrite


namespace JsProof.Objects.JSONRaw
#print axioms JsProof.Objects.JSONRaw.Grows.refl
#print axioms JsProof.Objects.JSONRaw.Grows.trans
#print axioms JsProof.Objects.JSONRaw.growth
#print axioms JsProof.Objects.JSONRaw.reserve_growth
#print axioms JsProof.Objects.JSONRaw.commit_growth
end JsProof.Objects.JSONRaw


namespace JsProof.Test262.JSONRawWrite
#print axioms JsProof.Test262.JSONRawWrite.cells_grow
#print axioms JsProof.Test262.JSONRawWrite.fields_grow
#print axioms JsProof.Test262.JSONRawWrite.grows
#print axioms JsProof.Test262.JSONRawWrite.no_hook
#print axioms JsProof.Test262.JSONRawWrite.verbatim
#print axioms JsProof.Test262.JSONRawWrite.called
#print axioms JsProof.Test262.JSONRawWrite.holds
#print axioms JsProof.Test262.JSONRawWrite.verified
#print axioms JsProof.Test262.JSONRawWrite.splitRows
#print axioms JsProof.Test262.JSONRawWrite.pass
end JsProof.Test262.JSONRawWrite
