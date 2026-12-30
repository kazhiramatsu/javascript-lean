import Test262SmTargetLexical
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTargetLexical.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : kind 2 (GeneratorMeta.ascii "eval('eval(`new.target`)')") = none := by kernel_rfl
example : kind 3 (GeneratorMeta.ascii "eval('eval(`new.target`)')") = some .value := by kernel_rfl
example : kind 3 (GeneratorMeta.ascii "eval('eval(`()=>new.target`)')") = some .closure := by kernel_rfl
example : kind 3 (GeneratorMeta.ascii "eval('eval(`x${new.target}`)')") = none := by kernel_rfl

example : inspect "new Function(\"(() => new.target)();\");\nassert.throws(SyntaxError,()=>eval(\"()=>new.target\"));\nfunction targetValue(v){ assert.sameValue((()=>new.target)(),v); assert.sameValue(eval(\"()=>new.target\")(),v); return (()=>new.target);}\nconst K=3;\nfor(let j=0;j<K;j++)assert.sameValue(targetValue(undefined)(),undefined);\nfor(let k=0;k<K;k++)assert.sameValue(new targetValue(targetValue)(),targetValue);" = some true := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof SyntaxError))throw x;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return indirectCode(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target`)')\"),t);\n}\nconst Count=8;\nfor(let k=0;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = some true := by kernel_rfl
example : inspect "function* enter(y){assert.sameValue(new.target,y);assert.sameValue(eval(\"new.target\"),y); assert.sameValue((()=>new.target)(),y);yield (()=>new.target)}\nconst Repeats=4;\nfor(let j=0;j<Repeats;j++)assert.sameValue(enter(undefined).next().value(),undefined);" = some true := by kernel_rfl
example : inspect "function* enter(y){assert.sameValue(new.target,y);assert.sameValue(eval(\"new.target\"),y); assert.sameValue((()=>new.target)(),y);yield\n(()=>new.target)}\nconst Repeats=4;\nfor(let j=0;j<Repeats;j++)assert.sameValue(enter(undefined).next().value(),undefined);" = none := by kernel_rfl
example : inspect "function* enter(y){assert.sameValue(new.target,y);assert.sameValue(eval(\"new.target\"),y); assert.sameValue((()=>new.target)(),y);yield (()=>new.target)}\nconst Repeats=4;\nfor(let j=0;j<Repeats;j++)assert.sameValue(enter(undefined).next().done(),undefined);" = none := by kernel_rfl
example : inspect "function* enter(y){assert.sameValue(new.target,y);assert.sameValue(eval(\"()=>new.target\"),y); assert.sameValue((()=>new.target)(),y);yield (()=>new.target)}\nconst Repeats=4;\nfor(let j=0;j<Repeats;j++)assert.sameValue(enter(undefined).next().value(),undefined);" = some false := by kernel_rfl
example : inspect "Function(\"(() => new.target)();\");\nassert.throws(SyntaxError,()=>eval(\"()=>new.target\"));\nfunction targetValue(v){ assert.sameValue((()=>new.target)(),v); assert.sameValue(eval(\"()=>new.target\")(),v); return (()=>new.target);}\nconst K=3;\nfor(let j=0;j<K;j++)assert.sameValue(targetValue(undefined)(),undefined);\nfor(let k=0;k<K;k++)assert.sameValue(new targetValue(targetValue)(),targetValue);" = none := by kernel_rfl
example : inspect "new Function(\"(() => new.target)();\");\nassert.throws(SyntaxError,()=>eval(\"()=>new.target\"));\nfunction targetValue(v){ assert.sameValue((()=>new.target)(),v); assert.sameValue(eval(\"()=>new.target\")(),v); return\n(()=>new.target);}\nconst K=3;\nfor(let j=0;j<K;j++)assert.sameValue(targetValue(undefined)(),undefined);\nfor(let k=0;k<K;k++)assert.sameValue(new targetValue(targetValue)(),targetValue);" = none := by kernel_rfl
example : inspect "new Function(\"(() => new.target)();\");\nassert.throws(SyntaxError,()=>eval(\"()=>new.target,1\"));\nfunction targetValue(v){ assert.sameValue((()=>new.target)(),v); assert.sameValue(eval(\"()=>new.target\")(),v); return (()=>new.target);}\nconst K=3;\nfor(let j=0;j<K;j++)assert.sameValue(targetValue(undefined)(),undefined);\nfor(let k=0;k<K;k++)assert.sameValue(new targetValue(targetValue)(),targetValue);" = some false := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof SyntaxError))throw\nx;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return indirectCode(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target`)')\"),t);\n}\nconst Count=8;\nfor(let k=0;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = none := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof SyntaxError))throw x;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return indirectCode(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target`)')\"),t);\n}\nconst Count=0;\nfor(let k=0;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = none := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof SyntaxError))throw x;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return indirectCode(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target; 2`)')\"),t);\n}\nconst Count=8;\nfor(let k=0;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = some false := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof TypeError))throw x;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return indirectCode(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target`)')\"),t);\n}\nconst Count=8;\nfor(let k=0;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = none := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof SyntaxError))throw x;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return eval(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target`)')\"),t);\n}\nconst Count=8;\nfor(let k=0;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = none := by kernel_rfl
example : inspect "try {eval(\"new.target\"); assert.sameValue(false,true);} catch (x) {if (!(x instanceof SyntaxError))throw x;}\nassert.throws(SyntaxError,()=>eval(\"new.target\"));\nlet indirectCode=eval;\ntry {(function(){return indirectCode(\"new.target\")})();assert.sameValue(false,true);}catch(e){if(!(e instanceof SyntaxError))throw e;}\nfunction examine(t){\n assert.sameValue(eval(\"new.target\"),t);\n assert.sameValue((()=>eval(\"new.target\"))(),t);\n assert.sameValue(eval(\"eval('new.target')\"),t);\n assert.sameValue(eval(\"eval('eval(`new.target`)')\"),t);\n}\nconst Count=8;\nfor(let k=1;k<Count;k++)examine(undefined);\nfor(let j=0;j<Count;j++)new examine(examine);" = none := by kernel_rfl
example : inspect "function* enter(y){assert.sameValue(new.target,y);assert.sameValue(eval(\"new.target\"),y); assert.sameValue((()=>new.target)(),y);yield (()=>new.target)}\nconst Repeats=4;\nfor(let j=0;j<Repeats;j++)assert.sameValue(enter(undefined).next().value(),undefined);foo()" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.SmTargetLexical.Tests

#print axioms JsProof.Test262.SmTargetLexical.scheme
#print axioms JsProof.Test262.SmTargetLexical.piece
#print axioms JsProof.Test262.SmTargetLexical.lex
#print axioms JsProof.Test262.SmTargetLexical.Plan
#print axioms JsProof.Test262.SmTargetLexical.Probe
#print axioms JsProof.Test262.SmTargetLexical.Program
#print axioms JsProof.Test262.SmTargetLexical.evalCall
#print axioms JsProof.Test262.SmTargetLexical.globalArrow
#print axioms JsProof.Test262.SmTargetLexical.attempt
#print axioms JsProof.Test262.SmTargetLexical.opening
#print axioms JsProof.Test262.SmTargetLexical.arrow
#print axioms JsProof.Test262.SmTargetLexical.currentProbe
#print axioms JsProof.Test262.SmTargetLexical.probes
#print axioms JsProof.Test262.SmTargetLexical.escaped
#print axioms JsProof.Test262.SmTargetLexical.callable
#print axioms JsProof.Test262.SmTargetLexical.repeatBody
#print axioms JsProof.Test262.SmTargetLexical.parse
#print axioms JsProof.Test262.SmTargetLexical.Expr
#print axioms JsProof.Test262.SmTargetLexical.ResultKind
#print axioms JsProof.Test262.SmTargetLexical.inner
#print axioms JsProof.Test262.SmTargetLexical.decode
#print axioms JsProof.Test262.SmTargetLexical.Parsed
#print axioms JsProof.Test262.SmTargetLexical.decode_iff
#print axioms JsProof.Test262.SmTargetLexical.kind
#print axioms JsProof.Test262.SmTargetLexical.Route
#print axioms JsProof.Test262.SmTargetLexical.kind_iff
#print axioms JsProof.Test262.SmTargetLexical.Capture
#print axioms JsProof.Test262.SmTargetLexical.Capture.read
#print axioms JsProof.Test262.SmTargetLexical.Capture.inside
#print axioms JsProof.Test262.SmTargetLexical.captured
#print axioms JsProof.Test262.SmTargetLexical.saved
#print axioms JsProof.Test262.SmTargetLexical.ResultKind.answer
#print axioms JsProof.Test262.SmTargetLexical.Compute
#print axioms JsProof.Test262.SmTargetLexical.execute
#print axioms JsProof.Test262.SmTargetLexical.engine
#print axioms JsProof.Test262.SmTargetLexical.replay
#print axioms JsProof.Test262.SmTargetLexical.Performed
#print axioms JsProof.Test262.SmTargetLexical.performs
#print axioms JsProof.Test262.SmTargetLexical.Route.effective
#print axioms JsProof.Test262.SmTargetLexical.disabled
#print axioms JsProof.Test262.SmTargetLexical.Site
#print axioms JsProof.Test262.SmTargetLexical.Site.direct
#print axioms JsProof.Test262.SmTargetLexical.Site.outer
#print axioms JsProof.Test262.SmTargetLexical.Site.visible
#print axioms JsProof.Test262.SmTargetLexical.outside
#print axioms JsProof.Test262.SmTargetLexical.invalid
#print axioms JsProof.Test262.SmTargetLexical.globalEngine
#print axioms JsProof.Test262.SmTargetLexical.Rejected
#print axioms JsProof.Test262.SmTargetLexical.rejects
#print axioms JsProof.Test262.SmTargetLexical.parent
#print axioms JsProof.Test262.SmTargetLexical.has
#print axioms JsProof.Test262.SmTargetLexical.Identified
#print axioms JsProof.Test262.SmTargetLexical.identify
#print axioms JsProof.Test262.SmTargetLexical.Failed
#print axioms JsProof.Test262.SmTargetLexical.failed_iff
#print axioms JsProof.Test262.SmTargetLexical.compiled
#print axioms JsProof.Test262.SmTargetLexical.Compiled
#print axioms JsProof.Test262.SmTargetLexical.h0
#print axioms JsProof.Test262.SmTargetLexical.h1
#print axioms JsProof.Test262.SmTargetLexical.h2
#print axioms JsProof.Test262.SmTargetLexical.Plan.allowed
#print axioms JsProof.Test262.SmTargetLexical.Prepared
#print axioms JsProof.Test262.SmTargetLexical.prepared_iff
#print axioms JsProof.Test262.SmTargetLexical.Probe.accept
#print axioms JsProof.Test262.SmTargetLexical.Legal
#print axioms JsProof.Test262.SmTargetLexical.accept_iff
#print axioms JsProof.Test262.SmTargetLexical.Compared
#print axioms JsProof.Test262.SmTargetLexical.performed
#print axioms JsProof.Test262.SmTargetLexical.Legal.observation
#print axioms JsProof.Test262.SmTargetLexical.accepted
#print axioms JsProof.Test262.SmTargetLexical.Observations
#print axioms JsProof.Test262.SmTargetLexical.Body
#print axioms JsProof.Test262.SmTargetLexical.accepted_iff
#print axioms JsProof.Test262.SmTargetLexical.Body.observes
#print axioms JsProof.Test262.SmTargetLexical.closure
#print axioms JsProof.Test262.SmTargetLexical.save
#print axioms JsProof.Test262.SmTargetLexical.deliver
#print axioms JsProof.Test262.SmTargetLexical.frame
#print axioms JsProof.Test262.SmTargetLexical.returned
#print axioms JsProof.Test262.SmTargetLexical.frame_exact
#print axioms JsProof.Test262.SmTargetLexical.Returned
#print axioms JsProof.Test262.SmTargetLexical.escaped_ok
#print axioms JsProof.Test262.SmTargetLexical.pending
#print axioms JsProof.Test262.SmTargetLexical.frozen
#print axioms JsProof.Test262.SmTargetLexical.reply
#print axioms JsProof.Test262.SmTargetLexical.sent
#print axioms JsProof.Test262.SmTargetLexical.Yielded
#print axioms JsProof.Test262.SmTargetLexical.yielded
#print axioms JsProof.Test262.SmTargetLexical.exit
#print axioms JsProof.Test262.SmTargetLexical.context
#print axioms JsProof.Test262.SmTargetLexical.Visit
#print axioms JsProof.Test262.SmTargetLexical.visit
#print axioms JsProof.Test262.SmTargetLexical.Trace
#print axioms JsProof.Test262.SmTargetLexical.complete
#print axioms JsProof.Test262.SmTargetLexical.approved
#print axioms JsProof.Test262.SmTargetLexical.Runs
#print axioms JsProof.Test262.SmTargetLexical.approved_iff
#print axioms JsProof.Test262.SmTargetLexical.Runs.evalEnd
#print axioms JsProof.Test262.SmTargetLexical.Pass
#print axioms JsProof.Test262.SmTargetLexical.verified
#print axioms JsProof.Test262.SmTargetLexical.Pass.replay
