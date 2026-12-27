import Test262ArgumentProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentProbes.Controls1

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem own_ok : checked .both false r#"function f() { return arguments.hasOwnProperty("callee"); }
try { if (f() !== true) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem own_changed : checked .both false r#"function f() { return arguments.hasOwnProperty("callee"); }
try { if (f() !== false) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem own_length_ok : checked .both false r#"function f() { return arguments.hasOwnProperty("length"); }
try { if (f() !== true) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem own_length_changed : checked .both false r#"function f() { return arguments.hasOwnProperty("length"); }
try { if (f() !== false) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem enum_ok : checked .both false r#"function f() { for (var x in arguments) { if (x === "callee") { return false; } } return true; }
try { if (f() !== true) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem enum_changed : checked .both false r#"function f() { for (var x in arguments) { if (x === "callee") { return false; } } return true; }
try { if (f() !== false) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem delete_length_ok : checked .both false r#"function f() { return (delete arguments.length); }
try { if (f() !== true) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem delete_length_changed : checked .both false r#"function f() { return (delete arguments.length); }
try { if (f() !== false) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem delete_callee_ok : checked .sloppy false r#"function f() { return (delete arguments.callee); }
try { if (f() !== true) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem delete_callee_changed : checked .sloppy false r#"function f() { return (delete arguments.callee); }
try { if (f() !== false) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem return_fn_ok : checked .sloppy false r#"function f() { return arguments.callee; }
try { if (f !== f()) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem return_fn_changed : checked .sloppy false r#"function f() { return arguments.length; }
try { if (f !== f()) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem read_length_ok : checked .both false r#"function f() { return arguments.length; }
try { if (f(1, 3, null) !== 3) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem read_length_changed : checked .both false r#"function f() { return arguments.length; }
try { if (f(1, 3, null) !== 2) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem compare_returned_ok : checked .both false r#"function f() { return arguments; }
try { if (f(1, 3).length !== 2) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem compare_returned_changed : checked .both false r#"function f() { return arguments; }
try { if (f(1, 3).length !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem update_length_ok : checked .both false r#"function f() { arguments.length = 11; return arguments; }
try { if (f(1, 2).length !== 11) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem update_length_changed : checked .both false r#"function f() { arguments.length = 11; return arguments; }
try { if (f(1, 2).length !== 2) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentProbes.Controls1.own_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.own_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.own_length_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.own_length_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.enum_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.enum_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.delete_length_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.delete_length_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.delete_callee_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.delete_callee_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.return_fn_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.return_fn_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.read_length_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.read_length_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.compare_returned_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.compare_returned_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls1.update_length_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls1.update_length_changed

end JsProof.Test262.ArgumentProbes.Controls1
