import Test262TailPosition
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.TailPosition.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (succeeds mode)

example : TemplateTail.helper "var $MAX_ITERATIONS=50000;" = some 50000 := by kernel_rfl
example : TemplateTail.helper "var $MAX_ITERATIONS=50000;" ≠ some TemplateTail.count := by decide
example : TemplateTail.helper "var $MAX_ITERATIONS=100000; k();" = none := by kernel_rfl

def nested : Program :=
  ⟨.attempt (.caught true false),.group (.binary .and (.atom (.flag true)) .call)⟩

example : reached true nested = true := by kernel_rfl
example : execute nested 3 [] 4 = some (.undef,[]) := by kernel_rfl
example : execute nested 3 [] 3 = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return null??f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return undefined??f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return 0, f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return true?f(n-1):false;}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return false?0:f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return true&&f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return false||f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return(f(n-1));}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}{void 0;return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}do{return f(n-1);}while(true)}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}for(const x=0;;){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}for(let x=0;;){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}var x;for(x=0;x<1;++x){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}for(var x=0;;){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}if(false){}else{return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}if(true){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}test262:return f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}switch(0){case 0:return f(n-1);default:}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}switch(0){default:return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}try{}catch(err){}finally{return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}try{throw null;}catch(err){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}try{}finally{return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}while(true){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some true := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1),0;}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return false&&f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return true||f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return 0??f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1)?true:false;}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return true?0:f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}if(false){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}while(false){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}try{throw null;}catch(err){return f(n-1);}finally{}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}switch(0){case 1:return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return/*\n*/f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}try{throw\nnull;}catch(err){return f(n-1);}}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-0);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1)+1;}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return null??=f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return null? /* x */ ?f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return false| |f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect false "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = some false := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1 return;}return f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1);}(99));assert.sameValue(callCount,1);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,0);" = none := by kernel_rfl
example : inspect true "var callCount=0;/* synthetic */(function f(n){if(n===0){callCount+=1/*\n*/return;}return f(n-1);}($MAX_ITERATIONS));assert.sameValue(callCount,1);f(0);" = none := by kernel_rfl

end JsProof.Test262.TailPosition.Tests

#print axioms JsProof.Test262.TailPosition.Atom
#print axioms JsProof.Test262.TailPosition.Atom.value
#print axioms JsProof.Test262.TailPosition.Atom.truth
#print axioms JsProof.Test262.TailPosition.Atom.nullish
#print axioms JsProof.Test262.TailPosition.Op
#print axioms JsProof.Test262.TailPosition.Op.next
#print axioms JsProof.Test262.TailPosition.Term
#print axioms JsProof.Test262.TailPosition.Term.tail
#print axioms JsProof.Test262.TailPosition.Found
#print axioms JsProof.Test262.TailPosition.Term.eval
#print axioms JsProof.Test262.TailPosition.Selected
#print axioms JsProof.Test262.TailPosition.Selected.tail
#print axioms JsProof.Test262.TailPosition.Selected.eval
#print axioms JsProof.Test262.TailPosition.selected_iff
#print axioms JsProof.Test262.TailPosition.left_pending
#print axioms JsProof.Test262.TailPosition.atom_truth
#print axioms JsProof.Test262.TailPosition.Local
#print axioms JsProof.Test262.TailPosition.Local.names
#print axioms JsProof.Test262.TailPosition.extend
#print axioms JsProof.Test262.TailPosition.untouched
#print axioms JsProof.Test262.TailPosition.Binding
#print axioms JsProof.Test262.TailPosition.Protected
#print axioms JsProof.Test262.TailPosition.Region
#print axioms JsProof.Test262.TailPosition.Region.entry
#print axioms JsProof.Test262.TailPosition.Region.tail
#print axioms JsProof.Test262.TailPosition.Event
#print axioms JsProof.Test262.TailPosition.Path
#print axioms JsProof.Test262.TailPosition.Region.enter
#print axioms JsProof.Test262.TailPosition.Program
#print axioms JsProof.Test262.TailPosition.locate
#print axioms JsProof.Test262.TailPosition.Reached
#print axioms JsProof.Test262.TailPosition.locate_iff
#print axioms JsProof.Test262.TailPosition.caught_effects
#print axioms JsProof.Test262.TailPosition.reached
#print axioms JsProof.Test262.TailPosition.reached_iff
#print axioms JsProof.Test262.TailPosition.dispatch
#print axioms JsProof.Test262.TailPosition.step
#print axioms JsProof.Test262.TailPosition.projection
#print axioms JsProof.Test262.TailPosition.dispatch_eq
#print axioms JsProof.Test262.TailPosition.step_eq
#print axioms JsProof.Test262.TailPosition.Trace
#print axioms JsProof.Test262.TailPosition.trace_iff
#print axioms JsProof.Test262.TailPosition.run
#print axioms JsProof.Test262.TailPosition.run_eq
#print axioms JsProof.Test262.TailPosition.activated
#print axioms JsProof.Test262.TailPosition.execute
#print axioms JsProof.Test262.TailPosition.Execution
#print axioms JsProof.Test262.TailPosition.arbitrary
#print axioms JsProof.Test262.TailPosition.Execution.budget
#print axioms JsProof.Test262.TailPosition.Execution.unique
#print axioms JsProof.Test262.TailPosition.stable_count
#print axioms JsProof.Test262.TailPosition.once
#print axioms JsProof.Test262.TailPosition.site
#print axioms JsProof.Test262.TailPosition.expose
#print axioms JsProof.Test262.TailPosition.global_undefined
#print axioms JsProof.Test262.TailPosition.unshadowed
#print axioms JsProof.Test262.TailPosition.Lex.read
#print axioms JsProof.Test262.TailPosition.Lex.scan
#print axioms JsProof.Test262.TailPosition.Lex.Scanned
#print axioms JsProof.Test262.TailPosition.Lex.sound
#print axioms JsProof.Test262.TailPosition.Lex.Scanned.unique
#print axioms JsProof.Test262.TailPosition.lex
#print axioms JsProof.Test262.TailPosition.lexical
#print axioms JsProof.Test262.TailPosition.Read.bool
#print axioms JsProof.Test262.TailPosition.Read.simple
#print axioms JsProof.Test262.TailPosition.Read.operator
#print axioms JsProof.Test262.TailPosition.Read.expression
#print axioms JsProof.Test262.TailPosition.Read.returned
#print axioms JsProof.Test262.TailPosition.Read.wrap
#print axioms JsProof.Test262.TailPosition.Read.test
#print axioms JsProof.Test262.TailPosition.Read.loopBinding
#print axioms JsProof.Test262.TailPosition.Read.indexed
#print axioms JsProof.Test262.TailPosition.Read.existing
#print axioms JsProof.Test262.TailPosition.Read.branch
#print axioms JsProof.Test262.TailPosition.Read.casesOf
#print axioms JsProof.Test262.TailPosition.Read.protectedPart
#print axioms JsProof.Test262.TailPosition.Read.statement
#print axioms JsProof.Test262.TailPosition.Read.script
#print axioms JsProof.Test262.TailPosition.parse
#print axioms JsProof.Test262.TailPosition.parse_iff
#print axioms JsProof.Test262.TailPosition.succeeds
#print axioms JsProof.Test262.TailPosition.Pass
#print axioms JsProof.Test262.TailPosition.pass
#print axioms JsProof.Test262.TailPosition.replay
#print axioms JsProof.Test262.TailPosition.Pass.fixed
#print axioms JsProof.Test262.TailPosition.Pass.result
