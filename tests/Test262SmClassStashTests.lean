import Test262SmClassStash
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassStash.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def sample : Program := ⟨"init","read","saved","first","last",8⟩
example : (unbound sample).frame.self = none := by kernel_rfl
example : (filled sample).frame.self = some 11 := by kernel_rfl
example : (last sample).frame.self = some 11 := by kernel_rfl
example : (last sample).frame.env.h.nodes.length = 13 := by kernel_rfl
example : eligible {sample with prop:=9007199254740993} = false := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = some true := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=(()=>super());getIt=()=>this; } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = some true := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return\nmemo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=()=>super(); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()\n=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let getIt;\nclass start { constructor() { if(!getIt) getIt={prop:72}; return getIt; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),getIt);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return this; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),getIt());" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\n\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new child());\nassert.throws(ReferenceError,getIt);\nbuild();build();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl
example : inspect "let build; let getIt; let memo;\nclass start { constructor() { if(!memo) memo={prop:72}; return memo; } }\nclass child extends start { constructor() { build=()=>super();getIt=(()=>this); } }\nassert.throws(ReferenceError,()=>new start());\nassert.throws(ReferenceError,getIt);\nbuild();\nassert.throws(ReferenceError,build);\nassert.sameValue(getIt(),memo);" = none := by kernel_rfl

end JsProof.Test262.SmClassStash.Tests

#print axioms JsProof.Test262.SmClassStash.lex
#print axioms JsProof.Test262.SmClassStash.scheme
#print axioms JsProof.Test262.SmClassStash.piece
#print axioms JsProof.Test262.SmClassStash.Program
#print axioms JsProof.Test262.SmClassStash.eligible
#print axioms JsProof.Test262.SmClassStash.baseBody
#print axioms JsProof.Test262.SmClassStash.arrows
#print axioms JsProof.Test262.SmClassStash.parse
#print axioms JsProof.Test262.SmClassStash.fields
#print axioms JsProof.Test262.SmClassStash.entry
#print axioms JsProof.Test262.SmClassStash.links
#print axioms JsProof.Test262.SmClassStash.first
#print axioms JsProof.Test262.SmClassStash.second
#print axioms JsProof.Test262.SmClassStash.superArrow
#print axioms JsProof.Test262.SmClassStash.thisArrow
#print axioms JsProof.Test262.SmClassStash.inside
#print axioms JsProof.Test262.SmClassStash.escaped
#print axioms JsProof.Test262.SmClassStash.unbound
#print axioms JsProof.Test262.SmClassStash.Captures
#print axioms JsProof.Test262.SmClassStash.captured
#print axioms JsProof.Test262.SmClassStash.Failed
#print axioms JsProof.Test262.SmClassStash.failed
#print axioms JsProof.Test262.SmClassStash.Failed.probe
#print axioms JsProof.Test262.SmClassStash.literal
#print axioms JsProof.Test262.SmClassStash.prior
#print axioms JsProof.Test262.SmClassStash.invoked
#print axioms JsProof.Test262.SmClassStash.parent
#print axioms JsProof.Test262.SmClassStash.constructed
#print axioms JsProof.Test262.SmClassStash.created
#print axioms JsProof.Test262.SmClassStash.returned
#print axioms JsProof.Test262.SmClassStash.first_result
#print axioms JsProof.Test262.SmClassStash.again_result
#print axioms JsProof.Test262.SmClassStash.property
#print axioms JsProof.Test262.SmClassStash.superCall
#print axioms JsProof.Test262.SmClassStash.first_call
#print axioms JsProof.Test262.SmClassStash.repeated
#print axioms JsProof.Test262.SmClassStash.id
#print axioms JsProof.Test262.SmClassStash.filled
#print axioms JsProof.Test262.SmClassStash.last
#print axioms JsProof.Test262.SmClassStash.live_created
#print axioms JsProof.Test262.SmClassStash.live_filled
#print axioms JsProof.Test262.SmClassStash.live_last
#print axioms JsProof.Test262.SmClassStash.Initialized
#print axioms JsProof.Test262.SmClassStash.initialized
#print axioms JsProof.Test262.SmClassStash.Preserved
#print axioms JsProof.Test262.SmClassStash.Initialized.preserves
#print axioms JsProof.Test262.SmClassStash.compare
#print axioms JsProof.Test262.SmClassStash.Initialized.compares
#print axioms JsProof.Test262.SmClassStash.approved
#print axioms JsProof.Test262.SmClassStash.Runs
#print axioms JsProof.Test262.SmClassStash.approved_iff
#print axioms JsProof.Test262.SmClassStash.Runs.errors
#print axioms JsProof.Test262.SmClassStash.Runs.result
#print axioms JsProof.Test262.SmClassStash.Pass
#print axioms JsProof.Test262.SmClassStash.verified
#print axioms JsProof.Test262.SmClassStash.Pass.replay
