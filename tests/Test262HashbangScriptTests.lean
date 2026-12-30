import Test262HashbangScript
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HashbangScript.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : split (['\u00ef','\u00bb','\u00bf','#','!']) = none := by kernel_rfl
example : allowed true .wrapped = false := by kernel_rfl
example : tail ['x','\r','\n','z'] = ['\r','\n','z'] := by kernel_rfl
example : tail (bytes "abc\u2028i") = bytes "\u2028i" := by kernel_rfl
example : tail (bytes "abc\u2029i") = bytes "\u2029i" := by kernel_rfl
example : inspect "#! ignored\n{}" = some true := by kernel_rfl
example : inspect "#! \"use strict\"\rwith ({}) {}" = some true := by kernel_rfl
example : inspect "#!" = some true := by kernel_rfl
example : inspect "#!abc { }" = some true := by kernel_rfl
example : inspect "#!abc { }" = some true := by kernel_rfl
example : inspect "#! /*\r\n{}\n/* comment after */" = some true := by kernel_rfl
example : inspect "﻿#! ignored\n{}" = none := by kernel_rfl
example : inspect " #! ignored\n{}" = none := by kernel_rfl
example : inspect "\n#! ignored\n{}" = none := by kernel_rfl
example : inspect "//\n#! ignored\n{}" = none := by kernel_rfl
example : inspect "/* */#! ignored\n{}" = none := by kernel_rfl
example : inspect "#\\u0021\n{}" = none := by kernel_rfl
example : inspect "\\u0023!\n{}" = none := by kernel_rfl
example : inspect "#! ignored\n{}\n#!oops" = none := by kernel_rfl
example : inspect "#!abc !" = none := by kernel_rfl
example : inspect "#!\rwith ({}) {x}" = none := by kernel_rfl
example : inspect "#!\n'use strict';with({}) {}" = none := by kernel_rfl
example : inspect "#!abc᠎!" = some true := by kernel_rfl
example : inspect "#!\n{" = none := by kernel_rfl

end JsProof.Test262.HashbangScript.Tests

#print axioms JsProof.Test262.HashbangScript.tail
#print axioms JsProof.Test262.HashbangScript.Skipped
#print axioms JsProof.Test262.HashbangScript.tail_iff
#print axioms JsProof.Test262.HashbangScript.Skipped.boundary
#print axioms JsProof.Test262.HashbangScript.Skipped.unique
#print axioms JsProof.Test262.HashbangScript.split
#print axioms JsProof.Test262.HashbangScript.split_iff
#print axioms JsProof.Test262.HashbangScript.no_prefix
#print axioms JsProof.Test262.HashbangScript.bom
#print axioms JsProof.Test262.HashbangScript.scan
#print axioms JsProof.Test262.HashbangScript.Scanned
#print axioms JsProof.Test262.HashbangScript.scanned
#print axioms JsProof.Test262.HashbangScript.zero
#print axioms JsProof.Test262.HashbangScript.lex
#print axioms JsProof.Test262.HashbangScript.lexed
#print axioms JsProof.Test262.HashbangScript.Program
#print axioms JsProof.Test262.HashbangScript.parse
#print axioms JsProof.Test262.HashbangScript.unquoted
#print axioms JsProof.Test262.HashbangScript.fresh
#print axioms JsProof.Test262.HashbangScript.after
#print axioms JsProof.Test262.HashbangScript.run
#print axioms JsProof.Test262.HashbangScript.allocated
#print axioms JsProof.Test262.HashbangScript.finish
#print axioms JsProof.Test262.HashbangScript.expected
#print axioms JsProof.Test262.HashbangScript.executed
#print axioms JsProof.Test262.HashbangScript.allowed
#print axioms JsProof.Test262.HashbangScript.approved
#print axioms JsProof.Test262.HashbangScript.Pass
#print axioms JsProof.Test262.HashbangScript.verified
#print axioms JsProof.Test262.HashbangScript.Pass.replay
