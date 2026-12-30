import Test262RegExpLiveCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLiveCursor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLiveCursor.lexAll s | return false
  return (RegExpLiveCursor.parse ts).isSome

theorem excluded_loop : admitted r#"for(let mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_parameter : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(mode){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var Symbol=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){b.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_aliases : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",got);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return
3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_other_symbol : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.search]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_direct : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=q[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"for(var mode of ["y",""]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}counter++;"# = false := by kernel_rfl
theorem excluded_initial_global : admitted r#"for(var mode of ["g"]){var r=new RegExp("p",mode);r.lastIndex={valueOf(){r.compile("k");return 3;}};var got=r[Symbol.match]("k");assert.sameValue(got!==null,true);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_loop
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_parameter
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_aliases
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_other_symbol
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_direct
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpLiveCursor.Boundary.excluded_initial_global

end JsProof.Test262.RegExpLiveCursor.Boundary
