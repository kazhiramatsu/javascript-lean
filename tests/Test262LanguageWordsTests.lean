import Test262LanguageWords
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LanguageWords.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "var testVar=91;" = some true := by kernel_rfl
example : inspect false "var abstract=502;" = some true := by kernel_rfl
example : inspect false "var await;" = some true := by kernel_rfl
example : inspect false "var class=0;" = some false := by kernel_rfl
example : inspect false "var public=2;" = some false := by kernel_rfl
example : inspect false "var NaN=4;" = some false := by kernel_rfl
example : inspect false "var __proto__=1;" = some false := by kernel_rfl
example : inspect false "var foo=3;assert.sameValue(foo,3,'foo');" = some true := by kernel_rfl
example : inspect false "var foo=3;assert.sameValue(foo,4,'foo');" = some false := by kernel_rfl
example : inspect false "var foo=3;assert.sameValue(bar,3,'foo');" = none := by kernel_rfl
example : inspect false "v\\u0061r foo=3;" = none := by kernel_rfl
example : inspect true "var private=3; var priv\\u{61}te=4;{let private=7;}{let priv\\u{61}te=8;}{const private=9;}{const priv\\u{61}te=0;}" = some true := by kernel_rfl
example : inspect false "var private=3; var priv\\u{61}te=4;{let private=7;}{let priv\\u{61}te=8;}{const private=9;}{const priv\\u{61}te=0;}" = some false := by kernel_rfl
example : inspect true "var static=3; var \\u0073tatic=4;{let static=7;}{let \\u0073tatic=8;}{const static=9;}{const \\u0073tatic=0;}" = some true := by kernel_rfl
example : inspect true "var public=3; var publi\\u{0063}=4;{let public=7;}{let publi\\u{0063}=8;}{const public=9;}{const publi\\u{0063}=0;}" = some true := by kernel_rfl
example : inspect true "var let=3; var l\\u0065t=4;{let let=7;}{let l\\u0065t=8;}{const let=9;}{const l\\u0065t=0;}" = some false := by kernel_rfl
example : inspect true "var class=3; var cl\\u0061ss=4;{let class=7;}{let cl\\u0061ss=8;}{const class=9;}{const cl\\u0061ss=0;}" = some false := by kernel_rfl
example : inspect true "var protected=3; var protect\\u0065e=4;{let protected=7;}{let protect\\u0065e=8;}{const protected=9;}{const protect\\u0065e=0;}" = none := by kernel_rfl
example : inspect true "var static=3; var \\u0073tatic=4;{l\\u0065t static=7;}{let \\u0073tatic=8;}{const static=9;}{const \\u0073tatic=0;}" = none := by kernel_rfl
example : inspect true "var static=3; var \\u0073tatic=4;{let static=7;}{let \\u0073tatic=8;}{const next,static=9;}{const \\u0073tatic=0;}" = none := by kernel_rfl
example : inspect true "var static=3; var \\u0031tatic=4;{let static=7;}{let \\u0073tatic=8;}{const static=9;}{const \\u0073tatic=0;}" = none := by kernel_rfl
example : inspect true "var static=3; var \\u0073tatic=4\\u0066;{let static=7;}{let \\u0073tatic=8;}{const static=9;}{const \\u0073tatic=0;}" = none := by kernel_rfl
example : inspect true "var static=3; var \\u0073tatic=4;{let static=7;}{let \\u0073tatic=8;}{const static=9;}{const \\u0073tatic=0;}test;" = none := by kernel_rfl
example : inspect false "var Implements=42;assert.sameValue(Implements,42,'Implements');" = some true := by kernel_rfl

end JsProof.Test262.LanguageWords.Tests

#print axioms JsProof.Test262.LanguageWords.Spelling
#print axioms JsProof.Test262.LanguageWords.Spelling.asRole
#print axioms JsProof.Test262.LanguageWords.allowed
#print axioms JsProof.Test262.LanguageWords.accepted_iff
#print axioms JsProof.Test262.LanguageWords.unescaped
#print axioms JsProof.Test262.LanguageWords.reference
#print axioms JsProof.Test262.LanguageWords.Token
#print axioms JsProof.Test262.LanguageWords.Tokens
#print axioms JsProof.Test262.LanguageWords.take
#print axioms JsProof.Test262.LanguageWords.name
#print axioms JsProof.Test262.LanguageWords.step
#print axioms JsProof.Test262.LanguageWords.emit
#print axioms JsProof.Test262.LanguageWords.scan
#print axioms JsProof.Test262.LanguageWords.Scanned
#print axioms JsProof.Test262.LanguageWords.sound
#print axioms JsProof.Test262.LanguageWords.Scanned.deterministic
#print axioms JsProof.Test262.LanguageWords.lex
#print axioms JsProof.Test262.LanguageWords.scanned
#print axioms JsProof.Test262.LanguageWords.empty
#print axioms JsProof.Test262.LanguageWords.installed
#print axioms JsProof.Test262.LanguageWords.value
#print axioms JsProof.Test262.LanguageWords.create
#print axioms JsProof.Test262.LanguageWords.own
#print axioms JsProof.Test262.LanguageWords.read
#print axioms JsProof.Test262.LanguageWords.reassigned
#print axioms JsProof.Test262.LanguageWords.created
#print axioms JsProof.Test262.LanguageWords.slot
#print axioms JsProof.Test262.LanguageWords.ready
#print axioms JsProof.Test262.LanguageWords.Block
#print axioms JsProof.Test262.LanguageWords.block
#print axioms JsProof.Test262.LanguageWords.redeclared
#print axioms JsProof.Test262.LanguageWords.scope
#print axioms JsProof.Test262.LanguageWords.Program
#print axioms JsProof.Test262.LanguageWords.validClaim
#print axioms JsProof.Test262.LanguageWords.approved
#print axioms JsProof.Test262.LanguageWords.Shadowed
#print axioms JsProof.Test262.LanguageWords.shadows
#print axioms JsProof.Test262.LanguageWords.Single
#print axioms JsProof.Test262.LanguageWords.single
#print axioms JsProof.Test262.LanguageWords.Observed
#print axioms JsProof.Test262.LanguageWords.approved_iff
#print axioms JsProof.Test262.LanguageWords.initializer
#print axioms JsProof.Test262.LanguageWords.check
#print axioms JsProof.Test262.LanguageWords.named
#print axioms JsProof.Test262.LanguageWords.localBlock
#print axioms JsProof.Test262.LanguageWords.aliases
#print axioms JsProof.Test262.LanguageWords.parse
#print axioms JsProof.Test262.LanguageWords.lastSlot
#print axioms JsProof.Test262.LanguageWords.scriptResult
#print axioms JsProof.Test262.LanguageWords.completion
#print axioms JsProof.Test262.LanguageWords.Pass
#print axioms JsProof.Test262.LanguageWords.verified
#print axioms JsProof.Test262.LanguageWords.sloppyVerified
#print axioms JsProof.Test262.LanguageWords.Pass.replay
#print axioms JsProof.Test262.LanguageWords.no_injected_strict
