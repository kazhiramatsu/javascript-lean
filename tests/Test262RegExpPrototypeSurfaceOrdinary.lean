import Test262RegExpPrototypeSurface
import Test262Reflexivity
import Lean.Elab.Term

/-! The source, token stream, parsed program and sorted key comparison
are all checked by the kernel. Reification proposes intermediate values. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPrototypeSurface.Ordinary

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some p => some (check p)
    | none => none
  | .error _ => none

private theorem phased (source : String) (output : Bool) (t : Lex.Tokens × Program × Bool)
    (tokens : lexAll source = .ok t.1) (parsed : parse t.1 = some t.2.1)
    (keys : compareKeys (chars t.2.1.list t.2.1.extra) = t.2.2)
    (result : (t.2.2 && t.2.1.checks.all testPair &&
      Harness.same (.text RegExpPrototypeForeign.rendered) (.text t.2.1.display) &&
      Objects.Strings.allowed t.2.1.probe) = output) :
    checked source = some output := by
  rw [checked,tokens]
  dsimp only
  rw [parsed]
  dsimp only
  rw [check,keys,result]

elab "surfaceOrdinary%" raw:str : term => do
  let .ok ts := lexAll raw.getString | throwError "unsupported lexical structure"
  let some p := parse ts | throwError "unsupported prototype program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p,compareKeys (chars p.list p.extra)))

private def orientationInput : Lex.Tokens × Program × Bool := surfaceOrdinary% "const proto = RegExp.prototype;\nlet refs = \"Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match),\" +\n  \"global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices,\" +\n  \"flags,source,constructor,exec,compile,test,toString\";\nif (Object.prototype.toSource) { refs = \"legacy,\" + refs; }\nif (Symbol.matchAll) { refs += \",Symbol(Symbol.matchAll)\"; }\nassert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(\",\").sort());\nfunction pick(label) {\n  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);\n}\nassert.sameValue(pick(\"hasIndices\"),undefined);\nassert.sameValue(pick(\"flags\"),\"\");\nassert.sameValue(pick(\"source\"),\"(?:)\");\nassert.sameValue(proto.toString(),\"/(?:)/\");\nassert.throws(TypeError,()=>proto.compile(\"(\",\"bad\"));\nassert.throws(TypeError,()=>proto.test(\"az\"));\nassert.throws(TypeError,()=>proto.exec(\"s\"));"

theorem orientation : checked r#"const proto = RegExp.prototype;
let refs = "Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match)," +
  "global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices," +
  "flags,source,constructor,exec,compile,test,toString";
if (Object.prototype.toSource) { refs = "legacy," + refs; }
if (Symbol.matchAll) { refs += ",Symbol(Symbol.matchAll)"; }
assert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(",").sort());
function pick(label) {
  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);
}
assert.sameValue(pick("hasIndices"),undefined);
assert.sameValue(pick("flags"),"");
assert.sameValue(pick("source"),"(?:)");
assert.sameValue(proto.toString(),"/(?:)/");
assert.throws(TypeError,()=>proto.compile("(","bad"));
assert.throws(TypeError,()=>proto.test("az"));
assert.throws(TypeError,()=>proto.exec("s"));"# = some true :=
  phased _ _ orientationInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def reverse_orderInput : Lex.Tokens × Program × Bool := surfaceOrdinary% "const proto = RegExp.prototype;\nlet refs = \"Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match),\" +\n  \"global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices,\" +\n  \"constructor,flags,source,exec,compile,test,toString\";\nif (Object.prototype.toSource) { refs = \"legacy,\" + refs; }\nif (Symbol.matchAll) { refs += \",Symbol(Symbol.matchAll)\"; }\nassert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(\",\").sort());\nfunction pick(label) {\n  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);\n}\nassert.sameValue(pick(\"unicodeSets\"),undefined);\nassert.sameValue(pick(\"flags\"),\"\");\nassert.sameValue(pick(\"source\"),\"(?:)\");\nassert.sameValue(proto.toString(),\"/(?:)/\");\nassert.throws(TypeError,()=>proto.compile(\"(\",\"bad\"));\nassert.throws(TypeError,()=>proto.test(\"az\"));\nassert.throws(TypeError,()=>proto.exec(\"s\"));"

theorem reverse_order : checked r#"const proto = RegExp.prototype;
let refs = "Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match)," +
  "global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices," +
  "constructor,flags,source,exec,compile,test,toString";
if (Object.prototype.toSource) { refs = "legacy," + refs; }
if (Symbol.matchAll) { refs += ",Symbol(Symbol.matchAll)"; }
assert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(",").sort());
function pick(label) {
  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);
}
assert.sameValue(pick("unicodeSets"),undefined);
assert.sameValue(pick("flags"),"");
assert.sameValue(pick("source"),"(?:)");
assert.sameValue(proto.toString(),"/(?:)/");
assert.throws(TypeError,()=>proto.compile("(","bad"));
assert.throws(TypeError,()=>proto.test("az"));
assert.throws(TypeError,()=>proto.exec("s"));"# = some true :=
  phased _ _ reverse_orderInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

#print axioms JsProof.Test262.RegExpPrototypeSurface.Ordinary.orientation
#print axioms JsProof.Test262.RegExpPrototypeSurface.Ordinary.reverse_order

end JsProof.Test262.RegExpPrototypeSurface.Ordinary
