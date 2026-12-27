import Test262StringOwnMethod
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringOwnMethod.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem not_intrinsic : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.at}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem call_other : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=item.at();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem unknown : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=other.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem duplicate : accepted "var item={valueOf:4,valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem shadow : accepted "var String={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=String.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem corrupt : accepted "var item={valueOf:4,toString:function(){throw read();},charAt:String.prototype.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem binder : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(result!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem alias : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var item=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem escape : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}e;" = false := by kernel_rfl

theorem line : accepted "var item={valueOf:4,toString:function(){throw\n'oops';},charAt:String.prototype.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem no_asi : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt} try{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem trailing : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt,other:1}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem proto : accepted "var item={__proto__:4,toString:function(){throw 'oops';},charAt:String.prototype.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

theorem inherited : accepted "var item={valueOf:4,toString:function(){throw 'oops';},charAt:other.charAt}\ntry{var result=item.charAt();throw new Test262Error('did not throw');}catch(e){if(e!=='oops'){throw new Test262Error('problem '+e);}}" = false := by kernel_rfl

end JsProof.Test262.StringOwnMethod.Boundary

#print axioms JsProof.Test262.StringOwnMethod.Boundary.not_intrinsic
#print axioms JsProof.Test262.StringOwnMethod.Boundary.call_other
#print axioms JsProof.Test262.StringOwnMethod.Boundary.unknown
#print axioms JsProof.Test262.StringOwnMethod.Boundary.duplicate
#print axioms JsProof.Test262.StringOwnMethod.Boundary.shadow
#print axioms JsProof.Test262.StringOwnMethod.Boundary.corrupt
#print axioms JsProof.Test262.StringOwnMethod.Boundary.binder
#print axioms JsProof.Test262.StringOwnMethod.Boundary.alias
#print axioms JsProof.Test262.StringOwnMethod.Boundary.escape
#print axioms JsProof.Test262.StringOwnMethod.Boundary.line
#print axioms JsProof.Test262.StringOwnMethod.Boundary.no_asi
#print axioms JsProof.Test262.StringOwnMethod.Boundary.trailing
#print axioms JsProof.Test262.StringOwnMethod.Boundary.proto
#print axioms JsProof.Test262.StringOwnMethod.Boundary.inherited
