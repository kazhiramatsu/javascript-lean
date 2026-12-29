import Test262ThisReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ThisReplace.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def first := "var x=3;"
def named := first ++ "function f(){x=this;return 'X';}"
def force := first ++ "function f(){'use strict';x=this;return 'X';}"
def op := "'abab'.replace('b',f)"
def wrapper := "function(){'use strict';return " ++ op ++ ";}()"
def factory := "(function(){'use strict';return function(){x=this;return 'X';}})()"
def made := "'abab'.replace('b'," ++ factory ++ ")"
def pair (expr expected x : String) :=
  "assert.sameValue(" ++ expr ++ ",'" ++ expected ++ "');assert.sameValue(x," ++ x ++ ");"
def branch (cond x : String) := "if((" ++ cond ++ ")||(x!==" ++ x ++ ")){throw 'bad';}"

example : test (named ++ pair op "aXab" "this") = true := by kernel_rfl
example : test (named ++ pair op "aXab" "undefined") true = true := by kernel_rfl
example : test (force ++ pair op "aXab" "undefined") = true := by kernel_rfl
example : test (named ++ pair wrapper "aXab" "this") = true := by kernel_rfl
example : test (named ++ pair wrapper "aXab" "undefined") = false := by kernel_rfl
example : test (first ++ pair made "aXab" "undefined") = true := by kernel_rfl
example : test (first ++ pair made "aXab" "this") = false := by kernel_rfl
example : test (force ++ branch (op ++ "!=='aXab'") "undefined") = true := by kernel_rfl
example : test (first ++ branch (made ++ "!=='aXab'") "undefined") true = true := by kernel_rfl
example : test (named ++ branch ("!(function(){'use strict';return " ++ op ++ "==='aXab';}())") "this") = true := by kernel_rfl
example : test (named ++ pair "'abc'.replace('',f)" "Xabc" "this") = true := by kernel_rfl
example : test (force ++ pair "'a😀b'.replace('b',f)" "a😀X" "undefined") = true := by kernel_rfl
example : test (named ++ pair "'abc'.replace('d',f)" "abc" "this") = false := by kernel_rfl
example : test (named ++ pair op "aXaX" "this") = false := by kernel_rfl
example : test (force ++ pair op "aXab" "this") = false := by kernel_rfl
example : test (named ++ pair made "aXab" "undefined") = false := by kernel_rfl
example : test (first ++ pair op "aXab" "this") = false := by kernel_rfl
example : test (named ++ pair "'abab'.replaceAll('b',f)" "aXaX" "this") = false := by kernel_rfl
example : test (named ++ pair "'abab'.replace('b',f,0)" "aXab" "this") = false := by kernel_rfl
example : test (first ++ "function f(){x=this;return\n'X';}" ++ pair op "aXab" "this") = false := by kernel_rfl
example : test (named ++ pair op "aXab" "this" ++ "x=3;") = false := by kernel_rfl
example : ((Input.mk [97,55357,56832,98] [98] [88]).apply true).map
    (fun out => out.attempted) = some [3] := by kernel_rfl


end JsProof.Test262.ThisReplace.Tests

#print axioms JsProof.Test262.ThisReplace.global
#print axioms JsProof.Test262.ThisReplace.fn
#print axioms JsProof.Test262.ThisReplace.root
#print axioms JsProof.Test262.ThisReplace.k
#print axioms JsProof.Test262.ThisReplace.cell
#print axioms JsProof.Test262.ThisReplace.owner
#print axioms JsProof.Test262.ThisReplace.initial
#print axioms JsProof.Test262.ThisReplace.read
#print axioms JsProof.Test262.ThisReplace.before
#print axioms JsProof.Test262.ThisReplace.receiver
#print axioms JsProof.Test262.ThisReplace.bind
#print axioms JsProof.Test262.ThisReplace.write
#print axioms JsProof.Test262.ThisReplace.write_own
#print axioms JsProof.Test262.ThisReplace.read_own
#print axioms JsProof.Test262.ThisReplace.Changed
#print axioms JsProof.Test262.ThisReplace.text
#print axioms JsProof.Test262.ThisReplace.callback
#print axioms JsProof.Test262.ThisReplace.callback_effect
#print axioms JsProof.Test262.ThisReplace.Input
#print axioms JsProof.Test262.ThisReplace.Input.job
#print axioms JsProof.Test262.ThisReplace.Input.ops
#print axioms JsProof.Test262.ThisReplace.Input.apply
#print axioms JsProof.Test262.ThisReplace.Input.Evaluated
#print axioms JsProof.Test262.ThisReplace.Input.entered
#print axioms JsProof.Test262.ThisReplace.effect
#print axioms JsProof.Test262.ThisReplace.Witness
#print axioms JsProof.Test262.ThisReplace.performed
#print axioms JsProof.Test262.ThisReplace.Witness.unique
#print axioms JsProof.Test262.ThisReplace.Input.assembled
#print axioms JsProof.Test262.ThisReplace.assembled
#print axioms JsProof.Test262.ThisReplace.Route
#print axioms JsProof.Test262.ThisReplace.Route.path
#print axioms JsProof.Test262.ThisReplace.Route.mode
#print axioms JsProof.Test262.ThisReplace.outside
#print axioms JsProof.Test262.ThisReplace.inside
#print axioms JsProof.Test262.ThisReplace.Program
#print axioms JsProof.Test262.ThisReplace.Program.mode
#print axioms JsProof.Test262.ThisReplace.Program.count
#print axioms JsProof.Test262.ThisReplace.same
#print axioms JsProof.Test262.ThisReplace.strings
#print axioms JsProof.Test262.ThisReplace.value
#print axioms JsProof.Test262.ThisReplace.ResultFrame
#print axioms JsProof.Test262.ThisReplace.run
#print axioms JsProof.Test262.ThisReplace.Runs
#print axioms JsProof.Test262.ThisReplace.Runs.effects
#print axioms JsProof.Test262.ThisReplace.Runs.observed
#print axioms JsProof.Test262.ThisReplace.run_iff
#print axioms JsProof.Test262.ThisReplace.Runs.unique
#print axioms JsProof.Test262.ThisReplace.part
#print axioms JsProof.Test262.ThisReplace.lex
#print axioms JsProof.Test262.ThisReplace.head
#print axioms JsProof.Test262.ThisReplace.callbackBody
#print axioms JsProof.Test262.ThisReplace.declared
#print axioms JsProof.Test262.ThisReplace.chosen
#print axioms JsProof.Test262.ThisReplace.Action
#print axioms JsProof.Test262.ThisReplace.replace
#print axioms JsProof.Test262.ThisReplace.returned
#print axioms JsProof.Test262.ThisReplace.wanted
#print axioms JsProof.Test262.ThisReplace.assertion
#print axioms JsProof.Test262.ThisReplace.close
#print axioms JsProof.Test262.ThisReplace.checked
#print axioms JsProof.Test262.ThisReplace.branch
#print axioms JsProof.Test262.ThisReplace.readProgram
#print axioms JsProof.Test262.ThisReplace.parse
#print axioms JsProof.Test262.ThisReplace.consumed
#print axioms JsProof.Test262.ThisReplace.succeeds
#print axioms JsProof.Test262.ThisReplace.check
#print axioms JsProof.Test262.ThisReplace.Effects
#print axioms JsProof.Test262.ThisReplace.succeeds_iff
#print axioms JsProof.Test262.ThisReplace.check_iff
#print axioms JsProof.Test262.ThisReplace.Pass
#print axioms JsProof.Test262.ThisReplace.pass_both
#print axioms JsProof.Test262.ThisReplace.pass_sloppy
#print axioms JsProof.Test262.ThisReplace.pass_strict
#print axioms JsProof.Test262.ThisReplace.replay
#print axioms JsProof.Test262.ThisReplace.Pass.observes
