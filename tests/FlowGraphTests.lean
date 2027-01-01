import FlowGraph
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
namespace JsProof.Flow.GraphTests

private def a (s : String) : Graph.File := ⟨"a.mjs",s⟩
private def b (s : String) : Graph.File := ⟨"b.js",s⟩

private def runEntry (files : List Graph.File) (args : List Val := []) : Option Reply := do
  let .ok img := Graph.link files | none
  let .done value _ := execute img.code 60 "a.mjs:go" args | none
  some value

private def fails (files : List Graph.File) : Bool :=
  match Graph.link files with
  | .error _ => true
  | .ok _ => false

private def target := b "export function id(x) {return x;}"
private def client := a "import {id} from './b.js'; export function go(x){return id(x);}"

theorem aliasIdentity :
    runEntry [a "import {id as x,id as y,} from './b.js'; export function go(){return x===y;}",target]
      = some (.ok (flag true)) := by kernel_rfl

theorem functionName :
    runEntry [a "import {id as other} from './b.js'; export function go(){return other.name;}",target]
      = some (.ok (text (ascii "id"))) := by kernel_rfl

theorem sharedState :
    runEntry [a "import {put} from './b.js'; export function go(){const t={x:false}; put(t); return t.x;}",
      b "export function put(box){box.x=true;}"] = some (.ok (flag true)) := by kernel_rfl

theorem acrossCatch :
    runEntry [a "import {fail} from './b.js'; export function go(){try{fail()}catch(v){return v}}",
      b "export function fail(){throw 9n;}"] = some (.ok (big 9)) := by kernel_rfl

theorem cyclic :
    runEntry [a "import {g} from './b.js'; export function go(x){if(x===0n){return true;} return g(x-1n);}",
      b "import {go} from './a.mjs'; export function g(y){return go(y);}"] [big 2]
      = some (.ok (flag true)) := by kernel_rfl

theorem shadowed :
    runEntry [a "import {id} from './b.js'; export function go(id){return id;}",target] [big 3]
      = some (.ok (big 3)) := by kernel_rfl

theorem privateNames :
    runEntry [a "import {g} from './b.js'; function f(){return false;} export function go(){return g();}",
      b "function f(){return true;} export function g(){return f();}"] = some (.ok (flag true)) :=
  by kernel_rfl

theorem missing : fails [client] = true := by kernel_rfl
theorem privateExport : fails [client,b "function id(x){return x;}"] = true := by kernel_rfl
theorem wrongName : fails [client,b "export function y(x){return x;}"] = true := by kernel_rfl
theorem duplicate : fails [client,target,target] = true := by kernel_rfl

theorem writes :
    fails [a "import {id} from './b.js'; export function go(){id=false;}",target] = true :=
  by kernel_rfl

theorem invalidAlias :
    fails [a "import {id as go} from './b.js'; export function go(){}",target] = true :=
  by kernel_rfl

theorem earlyLocal :
    runEntry [a "import {id} from './b.js'; export function go(){return id; const id=3;}",target]
      = some (.error .referenceError) := by kernel_rfl

theorem importedClosure :
    runEntry [a "import {make} from './b.js'; export function go(){const f=make();return f()===1n && f()===2n}",
      b "export function make(){const f=()=>++x;let x=0n;return f}"]
      = some (.ok (flag true)) := by kernel_rfl

theorem traversal :
    fails [a "import {id} from '../b.js'; export function go(){return id;}",target] = true :=
  by kernel_rfl

end JsProof.Flow.GraphTests

#print axioms JsProof.Flow.GraphTests.aliasIdentity
#print axioms JsProof.Flow.GraphTests.functionName
#print axioms JsProof.Flow.GraphTests.sharedState
#print axioms JsProof.Flow.GraphTests.acrossCatch
#print axioms JsProof.Flow.GraphTests.cyclic
#print axioms JsProof.Flow.GraphTests.shadowed
#print axioms JsProof.Flow.GraphTests.privateNames
#print axioms JsProof.Flow.GraphTests.missing
#print axioms JsProof.Flow.GraphTests.privateExport
#print axioms JsProof.Flow.GraphTests.wrongName
#print axioms JsProof.Flow.GraphTests.duplicate
#print axioms JsProof.Flow.GraphTests.writes
#print axioms JsProof.Flow.GraphTests.invalidAlias
#print axioms JsProof.Flow.GraphTests.earlyLocal
#print axioms JsProof.Flow.GraphTests.importedClosure
#print axioms JsProof.Flow.GraphTests.traversal
