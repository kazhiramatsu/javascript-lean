import Test262Reflexivity
import Test262ModuleDfs

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.ModuleDfs.Control
open Modules (File)

def api (n a b : String) :=
  "export function evaluated(name){if(!evaluated.order){evaluated.order=[];}" ++
    "evaluated.order.push(name);}" ++
    "export function check(promise){promise.then(()=>{" ++
    "assert.sameValue(evaluated.order.length," ++ n ++ ");" ++
    "assert.sameValue(evaluated.order[0],'" ++ a ++ "');" ++
    "assert.sameValue(evaluated.order[1],'" ++ b ++ "');}).then($DONE,$DONE);}"

def graph (imports tests target : String) : List File := [
  ⟨"./index.js",imports ++ tests⟩,
  ⟨"./watch.js","import {evaluated,check} from './index.js';check(import('" ++ target ++
    "')); evaluated('request');"⟩,
  ⟨"./data.js","import {evaluated} from './index.js';evaluated('data');"⟩]

def left := "import './watch.js';import './data.js';"
def right := "import './data.js';import './watch.js';"
def observe := api "2" "request" "data"

theorem request_first : Pass (graph left observe "./data.js") := sound (by kernel_rfl)
theorem request_last : Pass (graph right (api "2" "data" "request") "./data.js") := sound (by kernel_rfl)
theorem reordered : check (graph right observe "./data.js") = false := by kernel_rfl
theorem early : check (graph left (api "1" "request" "data") "./data.js") = false := by kernel_rfl
theorem unavailable : check (graph left observe "./lost.js") = false := by kernel_rfl
theorem missing : check (graph "import './data.js';" observe "./data.js") = false := by kernel_rfl
theorem extra : check (graph left (observe ++ "throw 1;") "./data.js") = false := by kernel_rfl

end JsProof.Test262.ModuleDfs.Control

#print axioms JsProof.Test262.ModuleDfs.Read.bodies
#print axioms JsProof.Test262.ModuleDfs.Read.decoded
#print axioms JsProof.Test262.ModuleDfs.first
#print axioms JsProof.Test262.ModuleDfs.pushed
#print axioms JsProof.Test262.ModuleDfs.called
#print axioms JsProof.Test262.ModuleDfs.Calls.unique
#print axioms JsProof.Test262.ModuleDfs.sound
#print axioms JsProof.Test262.ModuleDfs.Verified.no_reentry
#print axioms JsProof.Test262.ModuleDfs.Verified.all_runs
#print axioms JsProof.Test262.ModuleDfs.Control.request_first
#print axioms JsProof.Test262.ModuleDfs.Control.request_last
#print axioms JsProof.Test262.ModuleDfs.Control.reordered
#print axioms JsProof.Test262.ModuleDfs.Control.early
#print axioms JsProof.Test262.ModuleDfs.Control.unavailable
#print axioms JsProof.Test262.ModuleDfs.Control.missing
#print axioms JsProof.Test262.ModuleDfs.Control.extra
