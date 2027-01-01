import FlowSource
import Test262Reflexivity

/-! Executable closed examples, checked by the kernel. -/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace JsProof.Flow.SourceTests

private def accepted (s : String) : Bool :=
  match parse s with
  | .ok _ => true
  | .error _ => false

private def body (s : String) : Option (List Stmt) :=
  match parse ("function f(x,y,z){" ++ s ++ "}") with
  | .ok [d] => some d.body
  | _ => none

private def returned (s : String) : Option Expr :=
  match body ("return " ++ s ++ ";") with
  | some [.ret e] => some e
  | _ => none

private def x := Expr.ident "x"
private def y := Expr.ident "y"
private def z := Expr.ident "z"


theorem module_order :
    parse "export function run(x){return later(x)}function later(v){return v;}" =
      .ok [⟨"run", ["x"], true, [.ret (.call (.ident "later") [x])]⟩,
           ⟨"later", ["v"], false, [.ret (.ident "v")]⟩] := by kernel_rfl

theorem precedence :
    returned "x + y * -z < 1n === !x && y || z" =
      some (.binary .orOp (.binary .andOp
        (.binary .eq (.binary .lt (.binary .add x (.binary .mul y (.unary .neg z)))
          (.lit (big 1))) (.unary .not x)) y) z) := by kernel_rfl

theorem calls_and_keys :
    returned "(x ? y : z)(this, x.a)[y](z).default" =
      some (.get (.call (.index (.call (.choose x y z) [.self, .get x (key "a")]) y)
        [z]) (key "default")) := by kernel_rfl

theorem assignment :
    returned "x[y] = z.p = x ? y : z = void 0" =
      some (.assign (.index x y) (.assign (.get z (key "p"))
        (.choose x y (.assign z (.unary .voidOp (.lit (num 0))))))) := by kernel_rfl


theorem reserve_lexical :
    body "const fn=()=>n;let n=x;return fn()" =
      some [.reserve true "n",
        .declare false "fn" ((Expr.arrow [] [.ret (.ident "n")] (some [])).namedLocal "fn"),
        .initLexical "n" x,.ret (.call (.ident "fn") [])] ∧
    body "let i=i" = some [.reserve true "i",.initLexical "i" (.ident "i")] := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem arrow_names :
    returned "x=() => y" =
      some (.assign x ((Expr.arrow [] [.ret y] (some [])).namedLocal "x")) ∧
    returned "(x)=() => y" =
      some (.assign x (.arrow [] [.ret y] (some []))) ∧
    returned "x??=v => {return v}" =
      some (.modify .coalesce x ((Expr.arrow ["v"] [.ret (.ident "v")] (some [])).namedLocal "x")) ∧
    returned "(x)||=() => z" =
      some (.modify .orOp x (.arrow [] [.ret z] (some []))) := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem loop_and_cleanup :
    body "for(let i=0n;i<x;i=i+1n){try{continue;}catch(e){throw e;}finally{y[i]=z;}}" =
      some [.block [.declare true "i" (.lit (big 0)),
        .forLoop (.binary .lt (.ident "i") x)
          (.nextBinding "i" (.assign (.ident "i") (.binary .add (.ident "i") (.lit (big 1)))))
          (.block [.cleanup (.handle (.block [.nextLoop]) (some "e")
            (.block [.raise (.ident "e")]))
            (.block [.expr (.assign (.index y (.ident "i")) z)])])]] := by kernel_rfl

theorem empty_for :
    body "for(;;){break}" =
      some [.forLoop (.lit (flag true)) (.lit .undef) (.block [.breakLoop])] := by kernel_rfl

theorem control :
    body "while(x){if(y){break}else{continue}}try{throw x}catch{return;}" =
      some [.loop x (.block [.branch y (.block [.breakLoop]) (.block [.nextLoop])]),
        .handle (.block [.raise x]) none (.block [.ret (.lit .undef)])] := by kernel_rfl

theorem nested_if :
    body "if(x)if(y)return z;else throw x;else return y" =
      some [.branch x (.branch y (.ret z) (.raise x)) (.ret y)] := by kernel_rfl

theorem unbraced :
    body "if(x)return x" = some [.branch x (.ret x) .skip] ∧
    body "while(x)if(y)break;else continue;" =
      some [.loop x (.branch y .breakLoop .nextLoop)] ∧
    body "for(;x;y)if(z)return x;" =
      some [.forLoop x y (.branch z (.ret x) .skip)] := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem asi :
    body "return/*\r\n*/x // note\ny\n(z)" =
      some [.ret (.lit .undef), .expr x, .expr (.call y [z])] := by kernel_rfl

theorem equality_group :
    returned "x < y == z != x === y" =
      some (.binary .eq (.binary (.loose true)
        (.binary (.loose false) (.binary .lt x y) z) x) y) := by kernel_rfl

theorem record :
    returned "{default:null, 'a': '😀', a: '\\uD800',}" =
      some (.record [(some (.lit (keyValue (key "default"))), .lit (.primitive .null)),
        (some (.lit (keyValue (key "a"))), .lit (text [55357,56832])),
        (some (.lit (keyValue (key "a"))), .lit (text [55296]))]) := by kernel_rfl

theorem mixed_fields :
    returned "{__proto__: x, ['__proto__']: y, z}" =
      some (.record [(none,x), (some (.lit (keyValue (key "__proto__"))), y),
        (some (.lit (keyValue (key "z"))), z)]) := by kernel_rfl

theorem update_precedence :
    returned "x.y += z ??= ++x[y] + y--" =
      some (.modify .add (.get x (key "y")) (.modify .coalesce z
        (.binary .add (.update true false (.index x y)) (.update false true y)))) := by kernel_rfl

theorem update_line :
    body "x/*\n*/++y;" = some [.expr x, .expr (.update true false y)] := by kernel_rfl

theorem shadow :
    accepted "function f(x){{let x=1; const c=x; c=2;}return x}" = true := by kernel_rfl

theorem global_shadow :
    body "let undefined; return undefined" =
      some [.declare true "undefined" (.lit .undef),
        .ret (.ident "undefined")] := by kernel_rfl

theorem grouping :
    returned "(x ?? y) && (z || undefined)" =
      some (.binary .andOp (.binary .coalesce x y)
        (.binary .orOp z (.ident "undefined"))) := by kernel_rfl

private def bad (s : String) : Bool :=
  !accepted ("function f(x){" ++ s ++ "}")

theorem lexical_rejections :
    [ "throw\nx", "throw/*\r*/x", "throw/*\u2028*/x", "return 01", "return 0nfoo",
      "return 1.foo", "return '\\1'", "return x--x", "return 1/*" ].all bad = true := by
  kernel_rfl

theorem grammar_rejections :
    [ "if(x) let k = 1", "if(x);else const k = 2", "for(;;) let k", "while(x) const k=1",
      "try return x; finally {}", "try{}catch return x", "try{}finally return x",
      "if(x)return x else return y", "return x ?? x || x", "return x && x ?? x", "return x ?? x && x",
      "return {__proto__:x, __proto__:null}", "return {'__pro\\u0074o__':x,__proto__:x}",
      "return {[x]}", "return {missing}", "return {default}", "return {[missing]:x}",
      "return x\n=>x", "return (x)/*\n*/=>x", "return (x+y)=>x",
      "return (x,,)=>x", "return x=>", "return ()=>{return x}()",
      "return x()=x", "return x===>x", "try{}", "const c;", "for(;;++1){}",
      "x++=1", "x++.a", "(x+x)++", "return ++x++", "f++", "x ??= missing" ].all bad = true := by
  kernel_rfl

theorem scope_rejections :
    [ "break", "continue", "if(false){return missing}", "return; x = absent",
      "let x", "const x=1;", "f=x", "let a;const a=1",
      "for(let i=1;;){break}return i", "try{}catch(e){let e;}",
      "return (a,a)=>a", "return eval=>eval", "return (x)=>{let x}",
      "return x=>missing", "for(;;){let f=()=>{break}}", "while(x){let f=()=>{continue}}",
      "try{}catch(e){}return e", "let eval;", "let arguments;", "let undefined;let undefined;" ].all bad = true := by
  kernel_rfl

theorem file_rejections :
    [ "", "function f(){};", "function f(x,x){}", "function f(){}export function f(){}",
      "function await(){}", "function f(){} f()", "function f(){}//\u2029bad",
      "export default function f(){}", "function f(){return 0; if(false){new C()}}" ].all
        (fun s => !accepted s) = true := by kernel_rfl

end JsProof.Flow.SourceTests

#print axioms JsProof.Flow.SourceTests.module_order
#print axioms JsProof.Flow.SourceTests.precedence
#print axioms JsProof.Flow.SourceTests.calls_and_keys
#print axioms JsProof.Flow.SourceTests.assignment
#print axioms JsProof.Flow.SourceTests.reserve_lexical
#print axioms JsProof.Flow.SourceTests.arrow_names
#print axioms JsProof.Flow.SourceTests.loop_and_cleanup
#print axioms JsProof.Flow.SourceTests.empty_for
#print axioms JsProof.Flow.SourceTests.control
#print axioms JsProof.Flow.SourceTests.nested_if
#print axioms JsProof.Flow.SourceTests.unbraced
#print axioms JsProof.Flow.SourceTests.asi
#print axioms JsProof.Flow.SourceTests.equality_group
#print axioms JsProof.Flow.SourceTests.record
#print axioms JsProof.Flow.SourceTests.mixed_fields
#print axioms JsProof.Flow.SourceTests.update_precedence
#print axioms JsProof.Flow.SourceTests.update_line
#print axioms JsProof.Flow.SourceTests.shadow
#print axioms JsProof.Flow.SourceTests.global_shadow
#print axioms JsProof.Flow.SourceTests.grouping
#print axioms JsProof.Flow.SourceTests.lexical_rejections
#print axioms JsProof.Flow.SourceTests.grammar_rejections
#print axioms JsProof.Flow.SourceTests.scope_rejections
#print axioms JsProof.Flow.SourceTests.file_rejections
