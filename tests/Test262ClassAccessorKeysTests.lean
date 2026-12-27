import Test262ClassAccessorKeys
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassAccessorKeys.parse
#print axioms JsProof.Test262.ClassAccessorKeys.Program.both
#print axioms JsProof.Test262.ClassAccessorKeys.started_iff
#print axioms JsProof.Test262.ClassAccessorKeys.install_iff
#print axioms JsProof.Test262.ClassAccessorKeys.Installed.closure
#print axioms JsProof.Test262.ClassAccessorKeys.Installed.locals
#print axioms JsProof.Test262.ClassAccessorKeys.resume_iff
#print axioms JsProof.Test262.ClassAccessorKeys.initial_ignores
#print axioms JsProof.Test262.ClassAccessorKeys.finished_inert
#print axioms JsProof.Test262.ClassAccessorKeys.generated_iff
#print axioms JsProof.Test262.ClassAccessorKeys.Generated.both
#print axioms JsProof.Test262.ClassAccessorKeys.Generated.two_closures
#print axioms JsProof.Test262.ClassAccessorKeys.Join.computed
#print axioms JsProof.Test262.ClassAccessorKeys.joined_iff
#print axioms JsProof.Test262.ClassAccessorKeys.text_key
#print axioms JsProof.Test262.ClassAccessorKeys.Installed.preserves
#print axioms JsProof.Test262.ClassAccessorKeys.Joined.last
#print axioms JsProof.Test262.ClassAccessorKeys.member_iff
#print axioms JsProof.Test262.ClassAccessorKeys.missing
#print axioms JsProof.Test262.ClassAccessorKeys.targets_iff
#print axioms JsProof.Test262.ClassAccessorKeys.handle_iff
#print axioms JsProof.Test262.ClassAccessorKeys.Handled.found
#print axioms JsProof.Test262.ClassAccessorKeys.Handled.get
#print axioms JsProof.Test262.ClassAccessorKeys.Handled.set
#print axioms JsProof.Test262.ClassAccessorKeys.observed_iff
#print axioms JsProof.Test262.ClassAccessorKeys.assigned_iff
#print axioms JsProof.Test262.ClassAccessorKeys.Observed.immediate
#print axioms JsProof.Test262.ClassAccessorKeys.single_iff
#print axioms JsProof.Test262.ClassAccessorKeys.loops_iff
#print axioms JsProof.Test262.ClassAccessorKeys.Started.frame
#print axioms JsProof.Test262.ClassAccessorKeys.distinct
#print axioms JsProof.Test262.ClassAccessorKeys.Started.old_node
#print axioms JsProof.Test262.ClassAccessorKeys.Generated.publication
#print axioms JsProof.Test262.ClassAccessorKeys.false_key
#print axioms JsProof.Test262.ClassAccessorKeys.Installed.keeps_node
#print axioms JsProof.Test262.ClassAccessorKeys.initially_empty
#print axioms JsProof.Test262.ClassAccessorKeys.Empty.absent
#print axioms JsProof.Test262.ClassAccessorKeys.Single.empty
#print axioms JsProof.Test262.ClassAccessorKeys.Loops.both
#print axioms JsProof.Test262.ClassAccessorKeys.finish_iff
#print axioms JsProof.Test262.ClassAccessorKeys.run_iff
#print axioms JsProof.Test262.ClassAccessorKeys.check_iff
#print axioms JsProof.Test262.ClassAccessorKeys.Passed.unique
#print axioms JsProof.Test262.ClassAccessorKeys.pass
#print axioms JsProof.Test262.ClassAccessorKeys.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def generate (decl stat : Bool) (x y check : String) :=
  let field := if stat then "static " else ""
  let holder := if stat then "C" else "C.prototype"
  "var yieldSet,C,iter;function* g(){" ++
  (if decl then "class C_{" else "C=class{") ++
  field ++ "get [yield](){return 'hi';}" ++ field ++
  "set [yield](param){yieldSet=param;}}" ++
  (if decl then "C=C_;" else ";") ++
  "}iter=g();iter.next();iter.next('" ++ x ++ "');iter.next('" ++ y ++ "');" ++
  "assert.sameValue(" ++ holder ++ ".first,'hi');" ++ holder ++
  "['second']='bye';assert.sameValue(yieldSet,'" ++ check ++ "');"

def added (decl stat : Bool) (line value saved : String) :=
  let field := if stat then "static " else ""
  let holder := if stat then "C" else "C.prototype"
  "var _;var stringSet;" ++ (if decl then "class C{" else "var C=class{") ++
  field ++ "get [_='t'+'op'](){return" ++ line ++ "'hi';}" ++
  field ++ "set [_='to'+'p'](param){stringSet=param;}}" ++
  (if decl then "" else ";") ++
  "assert.sameValue(" ++ holder ++ "['top'],'" ++ value ++ "');" ++ holder ++
  "['top']='Y';assert.sameValue(stringSet,'" ++ saved ++ "');"

def twice (stat : Bool) (op readAt control : String) :=
  let field := if stat then "static " else ""
  let holder := if stat then "C" else "C.prototype"
  "var empty=Object.create(null);var C,value;for(C=class{" ++ field ++
  "get ['__proto__' " ++ op ++ " empty](){return 'ok';}};;){value=" ++ holder ++
  "['" ++ readAt ++ "'];" ++ control ++ "}assert.sameValue(value,'ok');" ++
  "for(C=class{" ++ field ++ "set ['constructor' in empty](param){value=param;}};;){" ++
  holder ++ ".false='next';break;}assert.sameValue(value,'next');"

theorem resume_pair : accepted (generate false false "first" "second" "bye") = true := by kernel_rfl
theorem resume_static : accepted (generate true true "first" "second" "bye") = true := by kernel_rfl
theorem swapped : accepted (generate true true "second" "first" "bye") = false := by kernel_rfl
theorem misdirected : accepted (generate true false "first" "first" "bye") = false := by kernel_rfl
theorem wrong_saved : accepted (generate false true "first" "second" "bad") = false := by kernel_rfl
theorem bad_property : accepted (generate false true "prototype" "second" "bye") = false := by kernel_rfl
theorem pair : accepted (added true false " " "hi" "Y") = true := by kernel_rfl
theorem pair_static : accepted (added false true " " "hi" "Y") = true := by kernel_rfl
theorem wrong_stored : accepted (added false true " " "hi" "Z") = false := by kernel_rfl
theorem wrong_get : accepted (added true true " " "bad" "Y") = false := by kernel_rfl
theorem split_return : accepted (added false false "/*\n*/" "hi" "Y") = false := by kernel_rfl
theorem normal_loops : accepted (twice false "in" "false" "break;") = true := by kernel_rfl
theorem static_loops : accepted (twice true "in" "false" "break;") = true := by kernel_rfl
theorem other_op : accepted (twice false "+" "false" "break;") = false := by kernel_rfl
theorem wrong_key : accepted (twice true "in" "true" "break;") = false := by kernel_rfl
theorem missing_break : accepted (twice false "in" "false" "") = false := by kernel_rfl
theorem more : accepted (twice true "in" "false" "break;" ++ "C;") = false := by kernel_rfl
end JsProof.Test262.ClassAccessorKeys
