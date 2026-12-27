import Test262StringConcatEffect
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringConcatEffect.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem strict_guard : accepted "var box=new String('before');\nbox.concat('after');\nif(box!=='before'){throw new Test262Error('box '+box);}" = false := by kernel_rfl

theorem identity : accepted "var box=new String('before');\nbox.concat('after');\nif(other!='before'){throw new Test262Error('box '+box);}" = false := by kernel_rfl

theorem mixed : accepted "var box=new String('before');\nbox.slice('after');\nif(box!='before'){throw new Test262Error('box '+box);}" = false := by kernel_rfl

theorem other_guard : accepted "var box=new String('before');\nbox.concat('after');\nif(box!=0){throw new Test262Error('box '+box);}" = false := by kernel_rfl

theorem argument_object : accepted "var box=new String('before');\nbox.concat({});\nif(box!='before'){throw new Test262Error('box '+box);}" = false := by kernel_rfl

theorem after : accepted "var box=new String('before');\nbox.concat('after');\nif(box!='before'){throw new Test262Error('box '+box);}box='other';" = false := by kernel_rfl

theorem wrong_method : accepted "var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};\nbase.concat=String.prototype.concat;\ntry{String.prototype.repeat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='base'){throw new Test262Error('different '+err);}}\nvar late;" = false := by kernel_rfl

theorem indirect : accepted "var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};\nbase.concat=String.prototype.concat;\ntry{String.prototype.concat.apply(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='base'){throw new Test262Error('different '+err);}}\nvar late;" = false := by kernel_rfl

theorem catch_name : accepted "var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};\nbase.concat=String.prototype.concat;\ntry{String.prototype.concat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(bad!=='base'){throw new Test262Error('different '+err);}}\nvar late;" = false := by kernel_rfl

theorem shadow_name : accepted "var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};\nbase.concat=String.prototype.concat;\ntry{String.prototype.concat.call(base,bad,base);throw new Test262Error('missing');}catch(err){if(err!=='base'){throw new Test262Error('different '+err);}}\nvar base;" = false := by kernel_rfl

theorem unresolved : accepted "var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};\nbase.concat=String.prototype.concat;\ntry{String.prototype.concat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='base'){throw new Test262Error('different '+err);}}\n" = false := by kernel_rfl

theorem unparsed : accepted "var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};\nbase.concat=String.prototype.concat;\ntry{String.prototype.concat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='base'){throw new Test262Error('different '+err);}}\nvar late;throw 'again';" = false := by kernel_rfl

end JsProof.Test262.StringConcatEffect.Boundary

#print axioms JsProof.Test262.StringConcatEffect.Boundary.strict_guard
#print axioms JsProof.Test262.StringConcatEffect.Boundary.identity
#print axioms JsProof.Test262.StringConcatEffect.Boundary.mixed
#print axioms JsProof.Test262.StringConcatEffect.Boundary.other_guard
#print axioms JsProof.Test262.StringConcatEffect.Boundary.argument_object
#print axioms JsProof.Test262.StringConcatEffect.Boundary.after
#print axioms JsProof.Test262.StringConcatEffect.Boundary.wrong_method
#print axioms JsProof.Test262.StringConcatEffect.Boundary.indirect
#print axioms JsProof.Test262.StringConcatEffect.Boundary.catch_name
#print axioms JsProof.Test262.StringConcatEffect.Boundary.shadow_name
#print axioms JsProof.Test262.StringConcatEffect.Boundary.unresolved
#print axioms JsProof.Test262.StringConcatEffect.Boundary.unparsed
