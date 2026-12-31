import Test262FunctionNameAssignment
import Lean.Elab.Term
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNameAssignment.Ordinary

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some p => some (check p)
    | none => none
  | .error _ => none

private structure Snapshot where
  c0 : SmScanner.Piece
  c1 : SmScanner.Piece
  c2 : SmScanner.Piece
  c3 : SmScanner.Piece
  c4 : SmScanner.Piece
  c5 : SmScanner.Piece
  c6 : SmScanner.Piece
  c7 : SmScanner.Piece
  program : FunctionNameAssignment.Program
  layout : FunctionNameAssignment.Layout
  chain : FunctionNameAssignment.Scan
  s1 : String
  s2 : String
  s3 : String
  s4 : String
  deriving Lean.ToExpr

elab "nameAssignmentChecksOrdinary%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal body) := info.value | throwError "expected a source literal"
  let .ok ts := SmScanner.lex FunctionNameAssignment.scheme body | throwError "unsupported FunctionNameAssignment Script token"
  let some layout := FunctionNameAssignment.layout ts | throwError "invalid Script layout"
  let some p := FunctionNameAssignment.decode layout | throwError "invalid FunctionNameAssignment Script test syntax"
  let some chain := FunctionNameAssignment.propose layout.a | throwError "assignment source partition"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array SmScanner.Piece := #[]
  for i in [:8] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (8-i)
    let mut ticks := 0
    let terminal := i == 7
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected name assignment checkpoint"
        let some (q,tail) := FunctionNameAssignment.piece line c cs | throwError "unsupported name assignment lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block FunctionNameAssignment.scheme ticks initial start
      | throwError "invalid name assignment block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid name assignment UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete name assignment partition"
  let s3 := c6.before c7.text
  let s2 := c4.before (c5.before s3)
  let s1 := c2.before (c3.before s2)
  let s4 := c1.before s1
  return Lean.ShareCommon.shareCommon (Lean.toExpr (Snapshot.mk c0 c1 c2 c3 c4 c5 c6 c7 p layout chain s1 s2 s3 s4))

private def tokens (proposal : Snapshot) := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))
private def body (proposal : Snapshot) := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))

private theorem via {s : String} {ok : Bool} (proposal : Snapshot)
    (b0 : proposal.c0.Verified FunctionNameAssignment.scheme false)
    (b1 : proposal.c1.Verified FunctionNameAssignment.scheme proposal.c0.next)
    (b2 : proposal.c2.Verified FunctionNameAssignment.scheme proposal.c1.next)
    (b3 : proposal.c3.Verified FunctionNameAssignment.scheme proposal.c2.next)
    (b4 : proposal.c4.Verified FunctionNameAssignment.scheme proposal.c3.next)
    (b5 : proposal.c5.Verified FunctionNameAssignment.scheme proposal.c4.next)
    (b6 : proposal.c6.Verified FunctionNameAssignment.scheme proposal.c5.next)
    (b7 : proposal.c7.Finished FunctionNameAssignment.scheme proposal.c6.next)
    (s3 : proposal.c6.before proposal.c7.text = proposal.s3)
    (s2 : proposal.c4.before (proposal.c5.before proposal.s3) = proposal.s2)
    (s1 : proposal.c2.before (proposal.c3.before proposal.s2) = proposal.s1)
    (s4 : proposal.c1.before proposal.s1 = proposal.s4)
    (s0 : proposal.c0.before proposal.s4 = s)
    (plain0 : FunctionNameAssignment.plain proposal.c0.text = true)
    (plain1 : FunctionNameAssignment.plain proposal.c1.text = true)
    (plain2 : FunctionNameAssignment.plain proposal.c2.text = true)
    (plain3 : FunctionNameAssignment.plain proposal.c3.text = true)
    (plain4 : FunctionNameAssignment.plain proposal.c4.text = true)
    (plain5 : FunctionNameAssignment.plain proposal.c5.text = true)
    (plain6 : FunctionNameAssignment.plain proposal.c6.text = true)
    (plain7 : FunctionNameAssignment.plain proposal.c7.text = true)
    (parsed : parse (tokens proposal) = some proposal.program)
    (done : check proposal.program = ok) : checked s = some ok := by
  have lex : SmScanner.lex scheme (body proposal) = .ok (tokens proposal) :=
    SmScanner.lexical (SmScanner.Piece.join b0
    (SmScanner.Piece.join b1
    (SmScanner.Piece.join b2
    (SmScanner.Piece.join b3
    (SmScanner.Piece.join b4
    (SmScanner.Piece.join b5
    (SmScanner.Piece.join b6
    (SmScanner.Piece.endOfInput b7))))))))
  have ready : plain (body proposal) = true :=
    FunctionNameAssignment.plain_before (a:=proposal.c0) plain0 (
    FunctionNameAssignment.plain_before (a:=proposal.c1) plain1 (
    FunctionNameAssignment.plain_before (a:=proposal.c2) plain2 (
    FunctionNameAssignment.plain_before (a:=proposal.c3) plain3 (
    FunctionNameAssignment.plain_before (a:=proposal.c4) plain4 (
    FunctionNameAssignment.plain_before (a:=proposal.c5) plain5 (
    FunctionNameAssignment.plain_before (a:=proposal.c6) plain6 (plain7)))))))
  have bind : body proposal = s := by rw [body,s3,s2,s1,s4,s0]
  rw [←bind,checked,lexed ready lex]
  dsimp only
  rw [parsed]
  exact congrArg some done

private def source_async_arrow := r#"var fooSymbol=Symbol('foo');
var emptySymbol=Symbol('');
var undefSymbol=Symbol();
var globalVar;
var exprs=[['async ()=>{}',false],];
function testAssignmentExpression(expr,named){eval(`var assignment;
assignment = ${expr};
assert.sameValue(assignment.name,named?'named':'assignment');
globalVar = ${expr};
assert.sameValue(globalVar.name,named?'named':'globalVar');
var obj={dynamic:null};
with(obj){dynamic=${expr};
}assert.sameValue(obj.dynamic.name,named?'named':'dynamic');
(function namedLambda(param1,param2){var assignedToNamedLambda;
assignedToNamedLambda=namedLambda = ${expr};
assert.sameValue(namedLambda.name,'namedLambda');
assert.sameValue(assignedToNamedLambda.name,named?'named':'namedLambda');
param1 = ${expr};
assert.sameValue(param1.name,named?'named':'param1');
{let param1 = ${expr};
assert.sameValue(param1.name,named?'named':'param1');
param2 = ${expr};
assert.sameValue(param2.name,named?'named':'param2');
}})();
{let nextedLexical1,nextedLexical2;
{let nextedLexical1 = ${expr};
assert.sameValue(nextedLexical1.name,named?'named':'nextedLexical1');
nextedLexical2 = ${expr};
assert.sameValue(nextedLexical2.name,named?'named':'nextedLexical2');
}}`);
eval(`var inParen;
(inParen)=${expr};
assert.sameValue(inParen.name,named?'named':'');
`);
if(!expr.includes('=>')){eval(`var a=true&& ${expr};
assert.sameValue(a.name,named?'named':'');
`);
}else{eval(`var a=true&& (${expr});
assert.sameValue(a.name,named?'named':'');
`);
}eval(`var obj={};
obj.prop=${expr};
assert.sameValue(obj.prop.name,named?'named':'');
obj['literal']=${expr};
assert.sameValue(obj['literal'].name,named?'named':'');
`);
eval(`var tmp=[${expr}];
assert.sameValue(tmp[0].name,named?'named':'');
var assignment;
assignment=tmp[0];
assert.sameValue(assignment.name,named?'named':'');
`);
}for(var [expr,named] of exprs){testAssignmentExpression(expr,named);
}function testVariableDeclaration(expr,named){eval(`var varDecl = ${expr};
assert.sameValue(varDecl.name,named?'named':'varDecl');
`);
}for(var [expr,named] of exprs){testVariableDeclaration(expr,named);
}function testLexicalBinding(expr,named){eval(`let lexical = ${expr};
assert.sameValue(lexical.name,named?'named':'lexical');
const constLexical = ${expr};
assert.sameValue(constLexical.name,named?'named':'constLexical');
`);
}for(var [expr,named] of exprs){testLexicalBinding(expr,named);
}"#
private def proposal_async_arrow : Snapshot := nameAssignmentChecksOrdinary% source_async_arrow
theorem async_arrow : checked source_async_arrow = some true := by
  apply via proposal_async_arrow
  case parsed =>
    apply assembled (s:=proposal_async_arrow.layout)
    case a0 =>
      apply staged (q:=proposal_async_arrow.chain)
      all_goals kernel_rfl
    all_goals kernel_rfl
  all_goals try unfold SmScanner.Piece.Verified
  all_goals try unfold SmScanner.Piece.Finished
  all_goals kernel_rfl
#print axioms JsProof.Test262.FunctionNameAssignment.Ordinary.async_arrow

private def source_class_alias := r#"var fooSymbol=Symbol('foo');
var emptySymbol=Symbol('');
var undefSymbol=Symbol();
var globalVar;
var exprs=[['class alias {}',true],];
function testAssignmentExpression(expr,named){eval(`var assignment;
assignment = ${expr};
assert.sameValue(assignment.name,named?'alias':'assignment');
globalVar = ${expr};
assert.sameValue(globalVar.name,named?'alias':'globalVar');
var obj={dynamic:null};
with(obj){dynamic=${expr};
}assert.sameValue(obj.dynamic.name,named?'alias':'dynamic');
(function namedLambda(param1,param2){var assignedToNamedLambda;
assignedToNamedLambda=namedLambda = ${expr};
assert.sameValue(namedLambda.name,'namedLambda');
assert.sameValue(assignedToNamedLambda.name,named?'alias':'namedLambda');
param1 = ${expr};
assert.sameValue(param1.name,named?'alias':'param1');
{let param1 = ${expr};
assert.sameValue(param1.name,named?'alias':'param1');
param2 = ${expr};
assert.sameValue(param2.name,named?'alias':'param2');
}})();
{let nextedLexical1,nextedLexical2;
{let nextedLexical1 = ${expr};
assert.sameValue(nextedLexical1.name,named?'alias':'nextedLexical1');
nextedLexical2 = ${expr};
assert.sameValue(nextedLexical2.name,named?'alias':'nextedLexical2');
}}`);
eval(`var inParen;
(inParen)=${expr};
assert.sameValue(inParen.name,named?'alias':'');
`);
if(!expr.includes('=>')){eval(`var a=true&& ${expr};
assert.sameValue(a.name,named?'alias':'');
`);
}else{eval(`var a=true&& (${expr});
assert.sameValue(a.name,named?'alias':'');
`);
}eval(`var obj={};
obj.prop=${expr};
assert.sameValue(obj.prop.name,named?'alias':'');
obj['literal']=${expr};
assert.sameValue(obj['literal'].name,named?'alias':'');
`);
eval(`var tmp=[${expr}];
assert.sameValue(tmp[0].name,named?'alias':'');
var assignment;
assignment=tmp[0];
assert.sameValue(assignment.name,named?'alias':'');
`);
}for(var [expr,named] of exprs){testAssignmentExpression(expr,named);
}function testVariableDeclaration(expr,named){eval(`var varDecl = ${expr};
assert.sameValue(varDecl.name,named?'alias':'varDecl');
`);
}for(var [expr,named] of exprs){testVariableDeclaration(expr,named);
}function testLexicalBinding(expr,named){eval(`let lexical = ${expr};
assert.sameValue(lexical.name,named?'alias':'lexical');
const constLexical = ${expr};
assert.sameValue(constLexical.name,named?'alias':'constLexical');
`);
}for(var [expr,named] of exprs){testLexicalBinding(expr,named);
}"#
private def proposal_class_alias : Snapshot := nameAssignmentChecksOrdinary% source_class_alias
theorem class_alias : checked source_class_alias = some true := by
  apply via proposal_class_alias
  case parsed =>
    apply assembled (s:=proposal_class_alias.layout)
    case a0 =>
      apply staged (q:=proposal_class_alias.chain)
      all_goals kernel_rfl
    all_goals kernel_rfl
  all_goals try unfold SmScanner.Piece.Verified
  all_goals try unfold SmScanner.Piece.Finished
  all_goals kernel_rfl
#print axioms JsProof.Test262.FunctionNameAssignment.Ordinary.class_alias

private def source_preserve_original := r#"var fooSymbol=Symbol('foo');
var emptySymbol=Symbol('');
var undefSymbol=Symbol();
var globalVar;
var exprs=[['function*(){}',false],['async function named(){}',true],];
function testAssignmentExpression(expr,named){eval(`var assignment;
assignment = ${expr};
assert.sameValue(assignment.name,named?'named':'assignment');
globalVar = ${expr};
assert.sameValue(globalVar.name,named?'named':'globalVar');
var obj={dynamic:null};
with(obj){dynamic=${expr};
}assert.sameValue(obj.dynamic.name,named?'named':'dynamic');
(function namedLambda(param1,param2){var assignedToNamedLambda;
assignedToNamedLambda=namedLambda = ${expr};
assert.sameValue(namedLambda.name,'namedLambda');
assert.sameValue(assignedToNamedLambda.name,named?'named':'namedLambda');
param1 = ${expr};
assert.sameValue(param1.name,named?'named':'param1');
{let param1 = ${expr};
assert.sameValue(param1.name,named?'named':'param1');
param2 = ${expr};
assert.sameValue(param2.name,named?'named':'param2');
}})();
{let nextedLexical1,nextedLexical2;
{let nextedLexical1 = ${expr};
assert.sameValue(nextedLexical1.name,named?'named':'nextedLexical1');
nextedLexical2 = ${expr};
assert.sameValue(nextedLexical2.name,named?'named':'nextedLexical2');
}}`);
eval(`var inParen;
(inParen)=${expr};
assert.sameValue(inParen.name,named?'named':'');
`);
if(!expr.includes('=>')){eval(`var a=true&& ${expr};
assert.sameValue(a.name,named?'named':'');
`);
}else{eval(`var a=true&& (${expr});
assert.sameValue(a.name,named?'named':'');
`);
}eval(`var obj={};
obj.prop=${expr};
assert.sameValue(obj.prop.name,named?'named':'');
obj['literal']=${expr};
assert.sameValue(obj['literal'].name,named?'named':'');
`);
eval(`var tmp=[${expr}];
assert.sameValue(tmp[0].name,named?'named':'');
var assignment;
assignment=tmp[0];
assert.sameValue(assignment.name,named?'named':'');
`);
}for(var [expr,named] of exprs){testAssignmentExpression(expr,named);
}function testVariableDeclaration(expr,named){eval(`var varDecl = ${expr};
assert.sameValue(varDecl.name,named?'named':'varDecl');
`);
}for(var [expr,named] of exprs){testVariableDeclaration(expr,named);
}function testLexicalBinding(expr,named){eval(`let lexical = ${expr};
assert.sameValue(lexical.name,named?'named':'lexical');
const constLexical = ${expr};
assert.sameValue(constLexical.name,named?'named':'constLexical');
`);
}for(var [expr,named] of exprs){testLexicalBinding(expr,named);
}"#
private def proposal_preserve_original : Snapshot := nameAssignmentChecksOrdinary% source_preserve_original
theorem preserve_original : checked source_preserve_original = some true := by
  apply via proposal_preserve_original
  case parsed =>
    apply assembled (s:=proposal_preserve_original.layout)
    case a0 =>
      apply staged (q:=proposal_preserve_original.chain)
      all_goals kernel_rfl
    all_goals kernel_rfl
  all_goals try unfold SmScanner.Piece.Verified
  all_goals try unfold SmScanner.Piece.Finished
  all_goals kernel_rfl
#print axioms JsProof.Test262.FunctionNameAssignment.Ordinary.preserve_original

end JsProof.Test262.FunctionNameAssignment.Ordinary
