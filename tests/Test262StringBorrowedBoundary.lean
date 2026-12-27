import Test262StringBorrowed
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBorrowed.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem foreign : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charAt;if((cell.charCodeAt(false)!==51)||(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem unknown : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(other.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem dynamic : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+call()+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem different : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(cell.charAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem tail : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}cell.done=1;" = false := by kernel_rfl

theorem spaced : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)| |(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem assignment : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||=(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem and : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)&&(cell.charCodeAt(true)!==55)){throw new Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

theorem shadow : accepted "var String=new Object(37);String.charCodeAt=String.prototype.charCodeAt;if((String.charCodeAt(false)!==51)||(String.charCodeAt(true)!==55)){throw new Test262Error('first '+String.charCodeAt(false)+' next '+String.charCodeAt(true));}" = false := by kernel_rfl

theorem duplicate : accepted "var q={toString:function(){return '\\u0061';}}\nvar n={toString:function(){return {};},toString:function(){return '2';}}\nif('banana'.indexOf(q,n)!==3){throw new Test262Error('order '+('banana'.indexOf(q,n)));}" = false := by kernel_rfl

theorem missing_asi : accepted "var q={toString:function(){return '\\u0061';}}var n={valueOf:function(){return {};},toString:function(){return '2';}}\nif('banana'.indexOf(q,n)!==3){throw new Test262Error('order '+('banana'.indexOf(q,n)));}" = false := by kernel_rfl

theorem indirect : accepted "var q={toString:function(){return '\\u0061';}}\nvar n={valueOf:function(){return {};},toString:function(){return '2';}}\nif('banana'.indexOf(q,p)!==3){throw new Test262Error('order '+('banana'.indexOf(q,n)));}" = false := by kernel_rfl

theorem spread : accepted "var q={toString:function(){return '\\u0061';}}\nvar n={valueOf:function(){return {};},toString:function(){return '2';}}\nif('banana'.indexOf(...q,n)!==3){throw new Test262Error('order '+('banana'.indexOf(q,n)));}" = false := by kernel_rfl

theorem throw_line : accepted "var cell=new Object(37);cell.charCodeAt=String.prototype.charCodeAt;if((cell.charCodeAt(false)!==51)||(cell.charCodeAt(true)!==55)){throw\nnew Test262Error('first '+cell.charCodeAt(false)+' next '+cell.charCodeAt(true));}" = false := by kernel_rfl

end JsProof.Test262.StringBorrowed.Boundary

#print axioms JsProof.Test262.StringBorrowed.Boundary.foreign
#print axioms JsProof.Test262.StringBorrowed.Boundary.unknown
#print axioms JsProof.Test262.StringBorrowed.Boundary.dynamic
#print axioms JsProof.Test262.StringBorrowed.Boundary.different
#print axioms JsProof.Test262.StringBorrowed.Boundary.tail
#print axioms JsProof.Test262.StringBorrowed.Boundary.spaced
#print axioms JsProof.Test262.StringBorrowed.Boundary.assignment
#print axioms JsProof.Test262.StringBorrowed.Boundary.and
#print axioms JsProof.Test262.StringBorrowed.Boundary.shadow
#print axioms JsProof.Test262.StringBorrowed.Boundary.duplicate
#print axioms JsProof.Test262.StringBorrowed.Boundary.missing_asi
#print axioms JsProof.Test262.StringBorrowed.Boundary.indirect
#print axioms JsProof.Test262.StringBorrowed.Boundary.spread
#print axioms JsProof.Test262.StringBorrowed.Boundary.throw_line
