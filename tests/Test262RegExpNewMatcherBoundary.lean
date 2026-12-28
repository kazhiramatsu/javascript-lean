import Test262RegExpNewMatcher
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNewMatcher.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(hits){saved=hits; hits++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_reassign : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){box=s; hits++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_postfix : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits/*\n*/++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_return_line : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return\nbox;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_global : accepted "var rx=/./; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_symbol_name : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};\nrx[Symbol.match]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_wrong_target : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(box),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_wrong_saved : accepted "var rx=/./g; var hits=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,rx);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_reserved : accepted "var rx=/./g; var eval=0; var saved; var box={}; var subject=\"a-b\";\nRegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};\nrx[Symbol.matchAll]=null;\nassert.sameValue(subject.matchAll(rx),box);\nassert.sameValue(saved,subject);\nassert.sameValue(hits,1);" = false := by kernel_rfl

theorem excluded_delete_key : accepted "assert.sameValue(typeof String.prototype.matchAll, \"function\");\ndelete RegExp.prototype[Symbol.match];\nvar subject = \"a-b\";\nassert.throws(TypeError, function(){ subject.matchAll(/\\w/g); });" = false := by kernel_rfl

theorem excluded_wrong_error : accepted "assert.sameValue(typeof String.prototype.matchAll, \"function\");\ndelete RegExp.prototype[Symbol.matchAll];\nvar subject = \"a-b\";\nassert.throws(SyntaxError, function(){ subject.matchAll(/\\w/g); });" = false := by kernel_rfl

theorem excluded_trailing : accepted "assert.sameValue(typeof String.prototype.matchAll, \"function\");\ndelete RegExp.prototype[Symbol.matchAll];\nvar subject = \"a-b\";\nassert.throws(TypeError, function(){ subject.matchAll(/\\w/g); });\nvoid 0;" = false := by kernel_rfl

end JsProof.Test262.RegExpNewMatcher.Boundary

#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_reassign
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_symbol_name
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_wrong_saved
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_delete_key
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.RegExpNewMatcher.Boundary.excluded_trailing
