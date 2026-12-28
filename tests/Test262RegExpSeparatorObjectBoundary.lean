import Test262RegExpSeparatorObject
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSeparatorObject.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_line : accepted "var piece = { toString: function() { return\n/4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_comment : accepted "var piece = { toString: function() { return /*\n*/ /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_throw_cr : accepted "var piece = { toString: function() { throw\r/2/; } }; Number.prototype.split = String.prototype.split; try { var result = (23).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof RegExp, 'catch'); }" = false := by kernel_rfl

theorem excluded_renamed : accepted "var piece = { valueOf: function() { return /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_shadow : accepted "var piece = { toString: function() { return /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (TypeError) { assert(TypeError instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_rebound : accepted "var piece = { toString: function() { return /4/g; } }; Number.prototype.split = String.prototype.split; try { var piece = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_constructor : accepted "var piece = { toString: function() { return new RegExp(\"4\"); } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_after : accepted "var piece = { toString: function() { return /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }piece.x=1;" = false := by kernel_rfl

theorem excluded_injected : accepted "var piece = { toString: function() { piece.x=1; return /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

theorem excluded_target : accepted "var piece = { toString: function() { return /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof Number, 'catch'); }" = false := by kernel_rfl

theorem excluded_copy : accepted "var piece = { toString: function() { return /4/g; } }; Number.prototype.split = Number.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }" = false := by kernel_rfl

end JsProof.Test262.RegExpSeparatorObject.Boundary

#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_throw_cr
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_renamed
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_rebound
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_constructor
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_after
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_injected
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpSeparatorObject.Boundary.excluded_copy
