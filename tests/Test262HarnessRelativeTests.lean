import Test262HarnessRelative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessRelative.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : (JsProof.Values.Number.ofInt 123).strictEqual .nan = false := nan_never _
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),NaN);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = some true := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400001);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),NaN);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = some false := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),4);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = some false := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\n" = some false := by kernel_rfl
example : inspect "var thrown;\n\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),NaN);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = some false := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),0);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = none := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),NaN);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = none := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=null;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),NaN);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = none := by kernel_rfl
example : inspect "var thrown;\nassertRelativeDateMs(new Date(1970,0,2),86400000);\nassertRelativeDateMs(new Date(1970,0,1,0,0,-2,0),-2000);\nthrown=null;try{assertRelativeDateMs(new Date(4),3);}catch(err){thrown=err;}if(!thrown){throw\nnew Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date(1970,0),2);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}\nthrown=null;try{assertRelativeDateMs(new Date('host-dependent'),NaN);}catch(err){thrown=err;}if(!thrown){throw new Error(\"ok?\");}else if(thrown.constructor!==Test262Error){throw new Error(\"ctor?\");}" = none := by kernel_rfl

end JsProof.Test262.HarnessRelative.Tests

#print axioms JsProof.Test262.HarnessRelative.Error.copy
#print axioms JsProof.Test262.HarnessRelative.Error.reset
#print axioms JsProof.Test262.HarnessRelative.Error.caught
#print axioms JsProof.Test262.HarnessRelative.Error.Caught
#print axioms JsProof.Test262.HarnessRelative.Error.sound
#print axioms JsProof.Test262.HarnessRelative.Error.captures
#print axioms JsProof.Test262.HarnessRelative.lex
#print axioms JsProof.Test262.HarnessRelative.Failure
#print axioms JsProof.Test262.HarnessRelative.answer
#print axioms JsProof.Test262.HarnessRelative.Adjust
#print axioms JsProof.Test262.HarnessRelative.adjusted
#print axioms JsProof.Test262.HarnessRelative.nan_never
#print axioms JsProof.Test262.HarnessRelative.Failure.ok
#print axioms JsProof.Test262.HarnessRelative.Parser
#print axioms JsProof.Test262.HarnessRelative.Realized
#print axioms JsProof.Test262.HarnessRelative.mismatch
#print axioms JsProof.Test262.HarnessRelative.Program
#print axioms JsProof.Test262.HarnessRelative.approved
#print axioms JsProof.Test262.HarnessRelative.Thrown
#print axioms JsProof.Test262.HarnessRelative.thrown
#print axioms JsProof.Test262.HarnessRelative.Failures
#print axioms JsProof.Test262.HarnessRelative.failures
#print axioms JsProof.Test262.HarnessRelative.Runs
#print axioms JsProof.Test262.HarnessRelative.executed
#print axioms JsProof.Test262.HarnessRelative.Decode.head
#print axioms JsProof.Test262.HarnessRelative.Decode.args
#print axioms JsProof.Test262.HarnessRelative.Decode.good
#print axioms JsProof.Test262.HarnessRelative.Decode.fault
#print axioms JsProof.Test262.HarnessRelative.Decode.failBranch
#print axioms JsProof.Test262.HarnessRelative.Decode.failures
#print axioms JsProof.Test262.HarnessRelative.parse
#print axioms JsProof.Test262.HarnessRelative.Pass
#print axioms JsProof.Test262.HarnessRelative.verified
