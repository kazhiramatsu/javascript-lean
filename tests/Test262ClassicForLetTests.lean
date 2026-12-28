import Test262ClassicForLet
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForLet.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def asi (trivia : String) := "for(;false;)let" ++ trivia ++ "x=9;"
example : accepted (asi "/*\n*/") = true := by kernel_rfl
example : accepted (asi "/**/") = false := by kernel_rfl

example : accepted "for(;false;)let // line\n{}" = true := by kernel_rfl
example : accepted "for(;false;)let {}" = false := by kernel_rfl
example : accepted "for(;true;)let\nx=4;" = false := by kernel_rfl
example : accepted "for(;false;)let\n[x]=[1];" = false := by kernel_rfl
example : accepted "for(;false;)let\nx=4; x=8;" = false := by kernel_rfl
example : ¬Pass true (asi "\n") := no_strict _

def each (expr expected : String) :=
  "var let;let=8;for(let;;)break;assert.sameValue(let,8,'IdentifierReference');" ++
  "let=10;for(let=11;;)break;assert.sameValue(let," ++ expected ++ ",'AssignmentExpression');" ++
  "let=15;for(" ++ expr ++ ";;)break;assert.sameValue(let,15,'MemberExpression');"
example : accepted (each "[let][0]" "11") = true := by kernel_rfl
example : accepted (each "[let][0]" "10") = false := by kernel_rfl
example : accepted (each "[let][1]" "11") = false := by kernel_rfl
example : accepted (each "let[0]" "11") = false := by kernel_rfl
example : (after (some (.num 4))).2 = .own true (.num 4) := rfl
example : accepted "while(false)let\nx=7;" = true := by kernel_rfl
example : accepted "while(false)let/*\n*/{}" = true := by kernel_rfl
example : accepted "while(false)let/**/{}" = false := by kernel_rfl
example : accepted "while(false)let x=7;" = false := by kernel_rfl


end JsProof.Test262.ClassicForLet.Tests

#print axioms JsProof.Test262.ClassicForLet.Head
#print axioms JsProof.Test262.ClassicForLet.next
#print axioms JsProof.Test262.ClassicForLet.active
#print axioms JsProof.Test262.ClassicForLet.endOf
#print axioms JsProof.Test262.ClassicForLet.Evaluates
#print axioms JsProof.Test262.ClassicForLet.exact_head
#print axioms JsProof.Test262.ClassicForLet.breaks
#print axioms JsProof.Test262.ClassicForLet.Block
#print axioms JsProof.Test262.ClassicForLet.Block.agrees
#print axioms JsProof.Test262.ClassicForLet.Block.Success
#print axioms JsProof.Test262.ClassicForLet.Runs
#print axioms JsProof.Test262.ClassicForLet.finalValue
#print axioms JsProof.Test262.ClassicForLet.runs_iff
#print axioms JsProof.Test262.ClassicForLet.cold
#print axioms JsProof.Test262.ClassicForLet.never
#print axioms JsProof.Test262.ClassicForLet.after
#print axioms JsProof.Test262.ClassicForLet.global_write
#print axioms JsProof.Test262.ClassicForLet.lex
#print axioms JsProof.Test262.ClassicForLet.EmptyHead
#print axioms JsProof.Test262.ClassicForLet.EmptyHead.header
#print axioms JsProof.Test262.ClassicForLet.EmptyHead.machine
#print axioms JsProof.Test262.ClassicForLet.stops
#print axioms JsProof.Test262.ClassicForLet.Program
#print axioms JsProof.Test262.ClassicForLet.set
#print axioms JsProof.Test262.ClassicForLet.start
#print axioms JsProof.Test262.ClassicForLet.finish
#print axioms JsProof.Test262.ClassicForLet.named
#print axioms JsProof.Test262.ClassicForLet.asi
#print axioms JsProof.Test262.ClassicForLet.parse
#print axioms JsProof.Test262.ClassicForLet.check
#print axioms JsProof.Test262.ClassicForLet.Follows
#print axioms JsProof.Test262.ClassicForLet.Observed
#print axioms JsProof.Test262.ClassicForLet.check_iff
#print axioms JsProof.Test262.ClassicForLet.Pass
#print axioms JsProof.Test262.ClassicForLet.pass_sloppy
#print axioms JsProof.Test262.ClassicForLet.replay
#print axioms JsProof.Test262.ClassicForLet.no_strict
