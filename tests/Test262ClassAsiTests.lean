import Test262ClassAsi
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAsi
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassAsi.parse
#print axioms JsProof.Test262.ClassAsi.Program.both
#print axioms JsProof.Test262.ClassAsi.member_iff
#print axioms JsProof.Test262.ClassAsi.write_iff
#print axioms JsProof.Test262.ClassAsi.write_effect
#print axioms JsProof.Test262.ClassAsi.indexed_get
#print axioms JsProof.Test262.ClassAsi.observe_iff
#print axioms JsProof.Test262.ClassAsi.replay_iff
#print axioms JsProof.Test262.ClassAsi.run_iff
#print axioms JsProof.Test262.ClassAsi.check_iff
#print axioms JsProof.Test262.ClassAsi.Passed.unique
#print axioms JsProof.Test262.ClassAsi.pass
#print axioms JsProof.Test262.ClassAsi.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

#print axioms JsProof.Test262.ClassProcess.keys_iff
#print axioms JsProof.Test262.ClassProcess.apply_iff
#print axioms JsProof.Test262.ClassProcess.run_iff
#print axioms JsProof.Test262.ClassProcess.Finished.once
#print axioms JsProof.Test262.ClassAsi.Read.no_bracket
#print axioms JsProof.Test262.ClassAsi.Read.no_in
#print axioms JsProof.Test262.ClassAsi.Read.index_continues
#print axioms JsProof.Test262.ClassAsi.Read.in_continues
#print axioms JsProof.Test262.ClassAsi.Read.key_continues
#print axioms JsProof.Test262.ClassAsi.Read.accessor_boundary

def same (location value : String) :=
  "assert.sameValue(" ++ location ++ "," ++ value ++ ",'observed');"

def own (owner name : String) (expected : Bool) :=
  "assert(" ++ (if expected then "" else "!") ++ "Object.prototype.hasOwnProperty.call(" ++
      owner ++ ",'" ++ name ++ "'),'ownership');"

def mutate (sep : String) :=
  "var obj={}\nvar C=class{x=obj" ++ sep ++ "['k']=7}\nvar c=new C();"

theorem continued : accepted (mutate "\n" ++ same "c.x" "7" ++
    same "obj['k']" "7" ++ own "c" "k" false) = true := by kernel_rfl
theorem wrong_receiver : accepted (mutate "\n" ++ own "c" "k" true) = false := by kernel_rfl
theorem explicit_break : accepted (mutate ";\n" ++ same "c.k" "7" ++
    own "obj" "k" false) = true := by kernel_rfl
theorem left_unchanged : accepted (mutate ";" ++ same "obj.k" "7") = false := by kernel_rfl
theorem stored_value : accepted (mutate "/*\n*/" ++ same "c.x" "7") = true := by kernel_rfl

def atIndex (sep wand : String) :=
  "class C{x='A😀B'" ++ sep ++ "[2]}\nlet c=new C();" ++ same "c.x" wand

theorem low_surrogate : accepted (atIndex "\n" "'\\uDE00'") = true := by kernel_rfl
theorem codepoint : accepted (atIndex "\n" "'B'") = false := by kernel_rfl
theorem separate_field : accepted (atIndex ";" "'A😀B'" ++ own "c" "2" true) = true := by kernel_rfl
theorem no_separate : accepted (atIndex "/*\n*/" "'A😀B'") = false := by kernel_rfl

def membership (sep n : String) :=
  "var x=1;var y=0;var z=[17];class C{a=x\nin\nz" ++ sep ++ "b=y in z}\nlet c=new C();" ++
   same "c.a" "false" ++ same "c.b" n ++ own "c" "in" false ++ own "c" "z" false

theorem membership_order : accepted (membership "\n" "true") = true := by kernel_rfl
theorem false_member : accepted (membership "\n" "false") = false := by kernel_rfl
theorem missing_terminator : accepted (membership " " "true") = false := by kernel_rfl

def identifiers (sep : String) (stat : Bool) :=
  "class C{accessor" ++ sep ++ "$;static accessor" ++ sep ++ "$;}let c=new C();" ++
  own "C" "accessor" true ++ own "C.prototype" "accessor" false ++
  own "C" "$" stat ++ own "c" "$" true ++ own "c" "accessor" true

theorem two_names : accepted (identifiers "\n" false) = true := by kernel_rfl
theorem comment_break : accepted (identifiers "/*\n*/" false) = true := by kernel_rfl
theorem no_break : accepted (identifiers "/* no break */" false) = false := by kernel_rfl
theorem not_static : accepted (identifiers "\n" true) = false := by kernel_rfl
end JsProof.Test262.ClassAsi
