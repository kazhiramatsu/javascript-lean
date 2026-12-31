import Test262FunctionApplyVectors
import Lean.Elab.Term
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionApplyVectors.Wrong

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
  program : FunctionApplyVectors.Program
  s1 : String
  s2 : String
  s3 : String
  deriving Lean.ToExpr

elab "vectorChecksWrong%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal body) := info.value | throwError "expected a source literal"
  let .ok ts := SmScanner.lex FunctionApplyVectors.scheme body | throwError "unsupported FunctionApplyVectors Script token"
  let some p := FunctionApplyVectors.parse ts | throwError "invalid FunctionApplyVectors Script test syntax"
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
        let c :: cs := chars | throwError "unexpected Alias checkpoint"
        let some (q,tail) := FunctionApplyVectors.piece line c cs | throwError "unsupported Alias lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block FunctionApplyVectors.scheme ticks initial start
      | throwError "invalid Alias block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid Alias UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete Alias partition"
  let s3 := c6.before c7.text
  let s2 := c4.before (c5.before s3)
  let s1 := c2.before (c3.before s2)
  return Lean.ShareCommon.shareCommon (Lean.toExpr (Snapshot.mk c0 c1 c2 c3 c4 c5 c6 c7 p s1 s2 s3))

private def tokens (proposal : Snapshot) := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))
private def body (proposal : Snapshot) := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))

private theorem via {s : String} {ok : Bool} (proposal : Snapshot)
    (b0 : proposal.c0.Verified FunctionApplyVectors.scheme false)
    (b1 : proposal.c1.Verified FunctionApplyVectors.scheme proposal.c0.next)
    (b2 : proposal.c2.Verified FunctionApplyVectors.scheme proposal.c1.next)
    (b3 : proposal.c3.Verified FunctionApplyVectors.scheme proposal.c2.next)
    (b4 : proposal.c4.Verified FunctionApplyVectors.scheme proposal.c3.next)
    (b5 : proposal.c5.Verified FunctionApplyVectors.scheme proposal.c4.next)
    (b6 : proposal.c6.Verified FunctionApplyVectors.scheme proposal.c5.next)
    (b7 : proposal.c7.Finished FunctionApplyVectors.scheme proposal.c6.next)
    (s3 : proposal.c6.before proposal.c7.text = proposal.s3)
    (s2 : proposal.c4.before (proposal.c5.before proposal.s3) = proposal.s2)
    (s1 : proposal.c2.before (proposal.c3.before proposal.s2) = proposal.s1)
    (s0 : proposal.c0.before (proposal.c1.before proposal.s1) = s)
    (plain0 : FunctionApplyVectors.plain proposal.c0.text = true)
    (plain1 : FunctionApplyVectors.plain proposal.c1.text = true)
    (plain2 : FunctionApplyVectors.plain proposal.c2.text = true)
    (plain3 : FunctionApplyVectors.plain proposal.c3.text = true)
    (plain4 : FunctionApplyVectors.plain proposal.c4.text = true)
    (plain5 : FunctionApplyVectors.plain proposal.c5.text = true)
    (plain6 : FunctionApplyVectors.plain proposal.c6.text = true)
    (plain7 : FunctionApplyVectors.plain proposal.c7.text = true)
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
    FunctionApplyVectors.plain_before (a:=proposal.c0) plain0 (
    FunctionApplyVectors.plain_before (a:=proposal.c1) plain1 (
    FunctionApplyVectors.plain_before (a:=proposal.c2) plain2 (
    FunctionApplyVectors.plain_before (a:=proposal.c3) plain3 (
    FunctionApplyVectors.plain_before (a:=proposal.c4) plain4 (
    FunctionApplyVectors.plain_before (a:=proposal.c5) plain5 (
    FunctionApplyVectors.plain_before (a:=proposal.c6) plain6 (plain7)))))))
  have bind : body proposal = s := by rw [body,s3,s2,s1,s0]
  rw [←bind,checked,lexed ready lex]
  dsimp only
  rw [parsed]
  exact congrArg some done

private def source_wrong_parent := r#"function fun(){}var global=this;
var nonfuns=[0];
for(var i=0,sz=nonfuns.length;
i<sz;
i++){var f=function(){Function.prototype.apply.apply(nonfuns[i],[false,3,7]);
};
var msg='invalid';
assert.throws(TypeError,f,msg);
}var thisObj={};
var currentThis,currentThisBox;
function funLength(){assert.sameValue(arguments.length,0,'d');
assert.sameValue(this,currentThis,'d');
}function strictFunLength(){'use strict';
assert.sameValue(arguments.length,0,'d');
assert.sameValue(this,currentThis,'d');
}currentThis=undefined;
strictFunLength.apply();
function funThisPrimitive(){assert.sameValue(arguments.length,0,'d');
assert.sameValue(this instanceof currentThisBox,true,'d'+currentThisBox);
assert.sameValue(this.valueOf(),currentThis,'d');
}currentThis=25;
currentThisBox=Number;
funThisPrimitive.apply(25,null);
var nonobjs=[false];
for(var i=0,sz=nonobjs.length;
i<sz;
i++){var f=function(){fun.apply(thisObj,nonobjs[i]);
};
var msg='invalid';
assert.throws(TypeError,f,msg);
}var args={get length(){throw -1;
}};
try{fun.apply(thisObj,args);
}catch(e){assert.sameValue(e,-1,'d');
}var called=false;
var argsObjectLength={length:{valueOf:function(){called=17;
return 2;
}}};
fun.apply({},argsObjectLength);
assert.sameValue(called,17,'d');
var upvar='x';
var argsObjectPrimitiveLength={length:{valueOf:function(){upvar='a';
return {};
},toString:function(){upvar=upvar==='z'?'b':'c';
return 1;
}}};
fun.apply({},argsObjectPrimitiveLength);
assert.sameValue(upvar,'c','d');
var seenThis,res,steps;
var argsAccessors={length:4,get 0(){steps.push('a');
return 22;
},get 1(){steps.push('c');
return 55;
},get 3(){steps.push('p');
return 69;
},};
Object.prototype[2]=89;
seenThis='not seen';
function argsAsArray(){seenThis=this;
steps.push(Math.PI);
return Array.prototype.map.call(arguments,function(v){return v;
});
}steps=[];
res=argsAsArray.apply(thisObj,argsAccessors);
assert.sameValue(seenThis,thisObj,'d');
assert.sameValue(steps.length,4,'d'+steps);
assert.sameValue(steps[0],'a','d');
assert.sameValue(steps[1],'c','d');
assert.sameValue(steps[2],'p','d');
assert.sameValue(steps[3],Math.PI,'d');
assert.sameValue(res.length,4,'d'+res);
assert.sameValue(res[0],22,'d');
assert.sameValue(res[1],55,'d');
assert.sameValue(res[2],81,'d');
assert.sameValue(res[3],69,'d');
seenThis='not seen';
function strictArgsAsArray(){'use strict';
seenThis=this;
steps.push(NaN);
return Array.prototype.map.call(arguments,function(v){return v;
});
}steps=[];
res=strictArgsAsArray.apply(null,argsAccessors);
assert.sameValue(seenThis,null,'d');
assert.sameValue(steps.length,4,'d'+steps);
assert.sameValue(steps[0],'a','d');
assert.sameValue(steps[1],'c','d');
assert.sameValue(steps[2],'p','d');
assert.sameValue(steps[3],0/0,'d');
assert.sameValue(res.length,4,'d'+res);
assert.sameValue(res[0],22,'d');
assert.sameValue(res[1],55,'d');
assert.sameValue(res[2],81,'d');
assert.sameValue(res[3],69,'d');
strictArgsAsArray.apply(-93,argsAccessors);
assert.sameValue(seenThis,-93,'d');
"#
private def proposal_wrong_parent : Snapshot := vectorChecksWrong% source_wrong_parent
theorem wrong_parent : checked source_wrong_parent = some false := by
  apply via proposal_wrong_parent
  all_goals try unfold SmScanner.Piece.Verified
  all_goals try unfold SmScanner.Piece.Finished
  all_goals kernel_rfl
#print axioms JsProof.Test262.FunctionApplyVectors.Wrong.wrong_parent

end JsProof.Test262.FunctionApplyVectors.Wrong
