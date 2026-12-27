import Test262ForOfLive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Live.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match read ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false


def mapCase (effect : String) :=
  "var map=new Map();var obj={};var iterationCount=0;" ++
  "var first=[NaN,obj];var second=[NaN,true];map.set(NaN,obj);" ++
  "for(var x of map){assert.sameValue(x[0],first[0]);assert.sameValue(x[1],first[1]);" ++
  "first=second;second=null;if(first!==null){" ++ effect ++ "}" ++
  "iterationCount+=1;}assert.sameValue(iterationCount,2);"

example : accepted (mapCase "map.delete(NaN);map.set(NaN,true);") = true := by kernel_rfl
example : accepted (mapCase "map.set(NaN,true);") = false := by kernel_rfl

def setCase (v op : String) :=
  "var set=new Set();var iterationCount=0;var first=true;var second=" ++ v ++
  ";set.add(true);for(var x of set){assert.sameValue(x,first);" ++
  "first=second;second=null;if(first" ++ op ++ "null){set.add(false);}" ++
  "iterationCount+=1;}assert.sameValue(iterationCount,2);"

example : accepted (setCase "false" "!==") = true := by kernel_rfl
example : accepted (setCase "false" "! ==") = false := by kernel_rfl
example : accepted (setCase "false" "!=/**/=") = false := by kernel_rfl
example : accepted (setCase "obj" "!==") = false := by kernel_rfl
example : accepted (setCase "null" "!==") = false := by kernel_rfl

def arrayCase (field extra : String) :=
  "var array=[9];var iterationCount=0;for(var x of array){" ++
  "assert.sameValue(x," ++ field ++ ");array.push(3);" ++ extra ++
  "iterationCount+=1;}assert.sameValue(iterationCount,1);"

example : accepted (arrayCase "9" "array.pop();") = true := by kernel_rfl
example : accepted (arrayCase "9" "") = false := by kernel_rfl
example : accepted (arrayCase "9" "set.delete(3);") = false := by kernel_rfl
example : accepted (arrayCase "3" "array.pop();") = false := by kernel_rfl
example : accepted (arrayCase "9" "array.pop();" ++ "x;") = false := by kernel_rfl

def pairCase (check : String) :=
  "var map=new Map();var iterationCount=0;map.set(null,undefined);" ++
  "for(var x of map){assert.sameValue(x[0],null);" ++ check ++
  "iterationCount+=1;}assert.sameValue(iterationCount,1);"

example : accepted (pairCase "assert.sameValue(x[1],undefined);") = true := by kernel_rfl
example : accepted (pairCase "assert.sameValue(x[0],undefined);") = false := by kernel_rfl
example : accepted (pairCase "") = false := by kernel_rfl

end JsProof.Test262.ForOf.Live.Tests

#print axioms JsProof.Test262.ForOf.Live.Atom
#print axioms JsProof.Test262.ForOf.Live.Sample
#print axioms JsProof.Test262.ForOf.Live.Kind
#print axioms JsProof.Test262.ForOf.Live.Kind.name
#print axioms JsProof.Test262.ForOf.Live.keyedKind
#print axioms JsProof.Test262.ForOf.Live.singletonId
#print axioms JsProof.Test262.ForOf.Live.registered
#print axioms JsProof.Test262.ForOf.Live.Collection
#print axioms JsProof.Test262.ForOf.Live.Collection.kind
#print axioms JsProof.Test262.ForOf.Live.Collection.Valid
#print axioms JsProof.Test262.ForOf.Live.Edit
#print axioms JsProof.Test262.ForOf.Live.change
#print axioms JsProof.Test262.ForOf.Live.edit
#print axioms JsProof.Test262.ForOf.Live.Changed
#print axioms JsProof.Test262.ForOf.Live.Edited
#print axioms JsProof.Test262.ForOf.Live.changed_iff
#print axioms JsProof.Test262.ForOf.Live.edited_iff
#print axioms JsProof.Test262.ForOf.Live.Changed.preserves
#print axioms JsProof.Test262.ForOf.Live.Edited.preserves
#print axioms JsProof.Test262.ForOf.Live.Scan
#print axioms JsProof.Test262.ForOf.Live.project
#print axioms JsProof.Test262.ForOf.Live.pull
#print axioms JsProof.Test262.ForOf.Live.Pull
#print axioms JsProof.Test262.ForOf.Live.pull_iff
#print axioms JsProof.Test262.ForOf.Live.exhausted_keys
#print axioms JsProof.Test262.ForOf.Live.gap
#print axioms JsProof.Test262.ForOf.Live.Goal
#print axioms JsProof.Test262.ForOf.Live.Goal.current
#print axioms JsProof.Test262.ForOf.Live.Goal.next
#print axioms JsProof.Test262.ForOf.Live.Goal.nonNull
#print axioms JsProof.Test262.ForOf.Live.Body
#print axioms JsProof.Test262.ForOf.Live.Body.edits
#print axioms JsProof.Test262.ForOf.Live.State
#print axioms JsProof.Test262.ForOf.Live.State.resume
#print axioms JsProof.Test262.ForOf.Live.Iterated
#print axioms JsProof.Test262.ForOf.Live.Iterated.effects
#print axioms JsProof.Test262.ForOf.Live.prepend
#print axioms JsProof.Test262.ForOf.Live.run
#print axioms JsProof.Test262.ForOf.Live.run_sound
#print axioms JsProof.Test262.ForOf.Live.Iterated.complete
#print axioms JsProof.Test262.ForOf.Live.run_iff
#print axioms JsProof.Test262.ForOf.Live.Program
#print axioms JsProof.Test262.ForOf.Live.Program.start
#print axioms JsProof.Test262.ForOf.Live.execute
#print axioms JsProof.Test262.ForOf.Live.History
#print axioms JsProof.Test262.ForOf.Live.history_iff
#print axioms JsProof.Test262.ForOf.Live.History.deterministic
#print axioms JsProof.Test262.ForOf.Live.History.result
#print axioms JsProof.Test262.ForOf.Live.different
#print axioms JsProof.Test262.ForOf.Live.piece
#print axioms JsProof.Test262.ForOf.Live.scan
#print axioms JsProof.Test262.ForOf.Live.lex
#print axioms JsProof.Test262.ForOf.Live.atom
#print axioms JsProof.Test262.ForOf.Live.dense
#print axioms JsProof.Test262.ForOf.Live.start
#print axioms JsProof.Test262.ForOf.Live.pair
#print axioms JsProof.Test262.ForOf.Live.message
#print axioms JsProof.Test262.ForOf.Live.messages
#print axioms JsProof.Test262.ForOf.Live.positions
#print axioms JsProof.Test262.ForOf.Live.sample
#print axioms JsProof.Test262.ForOf.Live.declarations
#print axioms JsProof.Test262.ForOf.Live.access
#print axioms JsProof.Test262.ForOf.Live.assertionHead
#print axioms JsProof.Test262.ForOf.Live.readField
#print axioms JsProof.Test262.ForOf.Live.constant
#print axioms JsProof.Test262.ForOf.Live.queuedField
#print axioms JsProof.Test262.ForOf.Live.shift
#print axioms JsProof.Test262.ForOf.Live.assertions
#print axioms JsProof.Test262.ForOf.Live.bodyEdits
#print axioms JsProof.Test262.ForOf.Live.read
#print axioms JsProof.Test262.ForOf.Live.fresh_after_pause
#print axioms JsProof.Test262.ForOf.Live.existing_after_pause
#print axioms JsProof.Test262.ForOf.Live.fresh_index
#print axioms JsProof.Test262.ForOf.Live.push_pop
#print axioms JsProof.Test262.ForOf.Live.visited
#print axioms JsProof.Test262.ForOf.Live.guard_skips
#print axioms JsProof.Test262.ForOf.Live.fresh
#print axioms JsProof.Test262.ForOf.Live.fresh_valid
#print axioms JsProof.Test262.ForOf.Live.check
#print axioms JsProof.Test262.ForOf.Live.Pass
#print axioms JsProof.Test262.ForOf.Live.pass_both
#print axioms JsProof.Test262.ForOf.Live.replay
