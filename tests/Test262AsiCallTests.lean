import Test262AsiCall
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Asi.Call.Cases
open Values

def verifies (s : String) (r : Report) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := Call.parse ts | return false
  return matchesReport p r

def accepts (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := Call.parse ts | return false
  return Call.check p

def n (k : Nat) := Datum.number (Number.ofNat k)
def v (k : Nat) := Expected.primitive (n k)

theorem case_direct :
    verifies "function f(t){return t+2}\nf\n(41)"
      ⟨n 43,[("f",.function)],1⟩ = true := by kernel_rfl

theorem case_return_line :
    verifies "function f(a){return\n3*a}f(7)"
      ⟨.undef,[("f",.function)],1⟩ = true := by kernel_rfl

theorem case_dead :
    verifies "function f(x){return\n t(t)}f(7)"
      ⟨.undef,[("f",.function)],1⟩ = true := by kernel_rfl

theorem case_comment :
    verifies "function f(x){return /* x\ny */ x}\nf(11)"
      ⟨.undef,[("f",.function)],1⟩ = true := by kernel_rfl

theorem case_inline :
    verifies "function f1(){return/* abc */ 2+5*4}f1()"
      ⟨n 22,[("f1",.function)],1⟩ = true := by kernel_rfl

theorem case_closure :
    verifies "var x=(function f(o){return {x:function(){return o+4}}})(6)\n.x()\nx"
      ⟨n 10,[("x",v 10)],2⟩ = true := by kernel_rfl

theorem case_mutate :
    verifies "var x=function(t){t.x=13; return t}\n(new Object()).x;\nx"
      ⟨n 13,[("x",v 13)],1⟩ = true := by kernel_rfl

theorem case_separate :
    verifies "var x=function(t){t.x=13;return t};\n(new Object()).x"
      ⟨.undef,[("x",.function)],0⟩ = true := by kernel_rfl

theorem case_nan_left :
    verifies "(\n{}\n)\n* 17"
      ⟨.number .nan,[],0⟩ = true := by kernel_rfl

theorem case_nan_right :
    verifies "47 *\n{}"
      ⟨.number .nan,[],0⟩ = true := by kernel_rfl

theorem case_hoisted :
    verifies "var t = 5, x=f(t)\nx\nfunction f(x){return 3*x}"
      ⟨n 15,[("t",v 5),("x",v 15),("f",.function)],1⟩ = true := by kernel_rfl

theorem case_late_global :
    accepts "var t=1,x=(function(){return {a:function(){return t}}})()\nt=42\nx.a()" = true := by kernel_rfl

theorem case_guard :
    verifies "var result=function f(x){return x}; if(typeof result!==\"function\")throw new Test262Error('type')"
      ⟨.undef,[("result",.function)],0⟩ = true := by kernel_rfl

theorem case_broken_comment :
    accepts "function f(){return /* a\nb */ (3} f()" = false := by kernel_rfl

theorem case_split :
    accepts "var x=(function (t){return t});\n(9)\nif(x!==9)throw new Test262Error('no')" = false := by kernel_rfl

theorem case_unbound :
    accepts "x=7" = false := by kernel_rfl

theorem case_notCallable :
    accepts "var a=9\n(3)" = false := by kernel_rfl

theorem case_recurse :
    accepts "function f(){return f()}f()" = false := by kernel_rfl

theorem case_block :
    accepts "{}*1" = false := by kernel_rfl

theorem case_dead_declaration :
    accepts "function f(t){return\nfunction f(x){return x}}f(9)" = false := by kernel_rfl

theorem case_missing_operand :
    accepts "var x=3 +\n" = false := by kernel_rfl

theorem case_invalid_write :
    accepts "function f(t){o.x=1;return t}f(new Object())" = false := by kernel_rfl

theorem case_bad_throw :
    accepts "if(3!==3) throw\n new Test262Error('x')" = false := by kernel_rfl

theorem case_escaped_call :
    accepts "function f(t){return\nt}\nif(f(4)!==4)throw new Test262Error('bare')" = false := by kernel_rfl

theorem case_guard_bad :
    accepts "function f(t){return t}\nif(f(7)!==8)throw new Test262Error('wrong')" = false := by kernel_rfl

theorem case_ignored :
    verifies "var x = 4\nx"
      ⟨n 4,[],0⟩ = false := by kernel_rfl

theorem case_wrong_count :
    verifies "function f(){return 1}\nf()"
      ⟨n 1,[("f",.function)],0⟩ = false := by kernel_rfl

end JsProof.Test262.Asi.Call.Cases

#print axioms JsProof.Test262.Asi.Call.Cases.case_direct
#print axioms JsProof.Test262.Asi.Call.Cases.case_return_line
#print axioms JsProof.Test262.Asi.Call.Cases.case_dead
#print axioms JsProof.Test262.Asi.Call.Cases.case_comment
#print axioms JsProof.Test262.Asi.Call.Cases.case_inline
#print axioms JsProof.Test262.Asi.Call.Cases.case_closure
#print axioms JsProof.Test262.Asi.Call.Cases.case_mutate
#print axioms JsProof.Test262.Asi.Call.Cases.case_separate
#print axioms JsProof.Test262.Asi.Call.Cases.case_nan_left
#print axioms JsProof.Test262.Asi.Call.Cases.case_nan_right
#print axioms JsProof.Test262.Asi.Call.Cases.case_hoisted
#print axioms JsProof.Test262.Asi.Call.Cases.case_late_global
#print axioms JsProof.Test262.Asi.Call.Cases.case_guard
#print axioms JsProof.Test262.Asi.Call.Cases.case_broken_comment
#print axioms JsProof.Test262.Asi.Call.Cases.case_split
#print axioms JsProof.Test262.Asi.Call.Cases.case_unbound
#print axioms JsProof.Test262.Asi.Call.Cases.case_notCallable
#print axioms JsProof.Test262.Asi.Call.Cases.case_recurse
#print axioms JsProof.Test262.Asi.Call.Cases.case_block
#print axioms JsProof.Test262.Asi.Call.Cases.case_dead_declaration
#print axioms JsProof.Test262.Asi.Call.Cases.case_missing_operand
#print axioms JsProof.Test262.Asi.Call.Cases.case_invalid_write
#print axioms JsProof.Test262.Asi.Call.Cases.case_bad_throw
#print axioms JsProof.Test262.Asi.Call.Cases.case_escaped_call
#print axioms JsProof.Test262.Asi.Call.Cases.case_guard_bad
#print axioms JsProof.Test262.Asi.Call.Cases.case_ignored
#print axioms JsProof.Test262.Asi.Call.Cases.case_wrong_count
#print axioms JsProof.Test262.Asi.Call.Read.separated
#print axioms JsProof.Test262.Asi.Call.Read.call_unchanged
#print axioms JsProof.Test262.Asi.Call.Read.field_unchanged
#print axioms JsProof.Test262.Asi.Call.Read.cannot_stop
#print axioms JsProof.Test262.Asi.Call.captured
#print axioms JsProof.Test262.Asi.Call.put_here
#print axioms JsProof.Test262.Asi.Call.allocate_lookup
#print axioms JsProof.Test262.Asi.Call.assigned
#print axioms JsProof.Test262.Asi.Call.returned_undefined
#print axioms JsProof.Test262.Asi.Call.returned_formal
#print axioms JsProof.Test262.Asi.Call.found
#print axioms JsProof.Test262.Asi.Call.no_dead_code
#print axioms JsProof.Test262.Asi.Call.ordered
#print axioms JsProof.Test262.Asi.Call.completed
#print axioms JsProof.Test262.Asi.Call.monotone
#print axioms JsProof.Test262.Asi.Call.increase
#print axioms JsProof.Test262.Asi.Call.stable
#print axioms JsProof.Test262.Asi.Call.Evaluates.unique
#print axioms JsProof.Test262.Asi.Call.assignment
#print axioms JsProof.Test262.Asi.Call.declared
#print axioms JsProof.Test262.Asi.Call.executed
#print axioms JsProof.Test262.Asi.Call.sound
#print axioms JsProof.Test262.Asi.Call.agrees
#print axioms JsProof.Test262.Asi.Call.reports
