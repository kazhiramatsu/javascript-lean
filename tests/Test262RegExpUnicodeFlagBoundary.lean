import Test262RegExpUnicodeFlag
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeFlag.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_mixed : accepted "var token;token=/\\uDE01/;Object.defineProperty(token,'unicode',{value:true});assert.notSameValue(token[Symbol.match]('\\uD83D\\uDE01z'),null);token=/\\uDE01/vg;Object.defineProperty(token,'unicodeSets',{value:false});assert.sameValue(token[Symbol.match]('\\uD83D\\uDE01z'),null);" = false := by kernel_rfl

theorem excluded_ref : accepted "var target=/^|\\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});other.unicode=false;assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D*z');target.unicode={};assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D\\uDE01z');" = false := by kernel_rfl

theorem excluded_property : accepted "var target=/^|\\uDE01/g;Object.defineProperty(target,'global',{writable:true});target.unicode=false;assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D*z');target.unicode={};assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D\\uDE01z');" = false := by kernel_rfl

theorem excluded_distinct : accepted "var second;token=/\\uDE01/;Object.defineProperty(token,'unicode',{value:true});assert.notSameValue(token[Symbol.match]('\\uD83D\\uDE01z'),null);token=/\\uDE01/v;Object.defineProperty(token,'unicodeSets',{value:false});assert.sameValue(token[Symbol.match]('\\uD83D\\uDE01z'),null);" = false := by kernel_rfl

theorem excluded_descriptor : accepted "var target=/^|\\uDE01/g;Object.defineProperty(target,'unicode',{writable:true,value:null});target.unicode=false;assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D*z');target.unicode={};assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D\\uDE01z');" = false := by kernel_rfl

theorem excluded_dynamic : accepted "var target=/^|\\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});target.unicode=false;assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D*z');target.unicode=new Object();assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D\\uDE01z');" = false := by kernel_rfl

theorem excluded_tail : accepted "var target=/^|\\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});target.unicode=false;assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D*z');target.unicode={};assert.sameValue(target[Symbol.replace]('\\uD83D\\uDE01z','*'),'*\\uD83D\\uDE01z');false;" = false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeFlag.Boundary

#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_ref
#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_property
#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_distinct
#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_descriptor
#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpUnicodeFlag.Boundary.excluded_tail
