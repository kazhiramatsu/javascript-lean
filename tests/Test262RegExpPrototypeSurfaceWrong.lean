import Test262RegExpPrototypeSurface
import Test262Reflexivity
import Lean.Elab.Term

/-! The source, token stream, parsed program and sorted key comparison
are all checked by the kernel. Reification proposes intermediate values. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPrototypeSurface.Wrong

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

elab "surfaceWrong%" raw:str : term => do
  let .ok ts := lexAll raw.getString | throwError "unsupported lexical structure"
  let some p := parse ts | throwError "unsupported prototype program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p,compareKeys (chars p.list p.extra)))

private def missing_methodInput : Lex.Tokens × Program × Bool := surfaceWrong% "const proto = RegExp.prototype;\nlet refs = \"Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match),\" +\n  \"global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices,\" +\n  \"flags,source,constructor,exec,test,toString\";\nif (Object.prototype.toSource) { refs = \"legacy,\" + refs; }\nif (Symbol.matchAll) { refs += \",Symbol(Symbol.matchAll)\"; }\nassert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(\",\").sort());\nfunction pick(label) {\n  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);\n}\nassert.sameValue(pick(\"hasIndices\"),undefined);\nassert.sameValue(pick(\"flags\"),\"\");\nassert.sameValue(pick(\"source\"),\"(?:)\");\nassert.sameValue(proto.toString(),\"/(?:)/\");\nassert.throws(TypeError,()=>proto.compile(\"(\",\"bad\"));\nassert.throws(TypeError,()=>proto.test(\"az\"));\nassert.throws(TypeError,()=>proto.exec(\"s\"));"

theorem missing_method : checked r#"const proto = RegExp.prototype;
let refs = "Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match)," +
  "global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices," +
  "flags,source,constructor,exec,test,toString";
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
assert.throws(TypeError,()=>proto.exec("s"));"# = some false :=
  phased _ _ missing_methodInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def duplicateInput : Lex.Tokens × Program × Bool := surfaceWrong% "const proto = RegExp.prototype;\nlet refs = \"Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match),\" +\n  \"global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices,\" +\n  \"flags,source,constructor,exec,exec,test,toString\";\nif (Object.prototype.toSource) { refs = \"legacy,\" + refs; }\nif (Symbol.matchAll) { refs += \",Symbol(Symbol.matchAll)\"; }\nassert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(\",\").sort());\nfunction pick(label) {\n  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);\n}\nassert.sameValue(pick(\"hasIndices\"),undefined);\nassert.sameValue(pick(\"flags\"),\"\");\nassert.sameValue(pick(\"source\"),\"(?:)\");\nassert.sameValue(proto.toString(),\"/(?:)/\");\nassert.throws(TypeError,()=>proto.compile(\"(\",\"bad\"));\nassert.throws(TypeError,()=>proto.test(\"az\"));\nassert.throws(TypeError,()=>proto.exec(\"s\"));"

theorem duplicate : checked r#"const proto = RegExp.prototype;
let refs = "Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match)," +
  "global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices," +
  "flags,source,constructor,exec,exec,test,toString";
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
assert.throws(TypeError,()=>proto.exec("s"));"# = some false :=
  phased _ _ duplicateInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def failed_brandInput : Lex.Tokens × Program × Bool := surfaceWrong% "const proto = RegExp.prototype;\nlet refs = \"Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match),\" +\n  \"global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices,\" +\n  \"flags,source,constructor,exec,compile,test,toString\";\nif (Object.prototype.toSource) { refs = \"legacy,\" + refs; }\nif (Symbol.matchAll) { refs += \",Symbol(Symbol.matchAll)\"; }\nassert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(\",\").sort());\nfunction pick(label) {\n  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);\n}\nassert.sameValue(pick(\"hasIndices\"),\"\");\nassert.sameValue(pick(\"flags\"),\"\");\nassert.sameValue(pick(\"source\"),\"(?:)\");\nassert.sameValue(proto.toString(),\"/(?:)/\");\nassert.throws(TypeError,()=>proto.compile(\"(\",\"bad\"));\nassert.throws(TypeError,()=>proto.test(\"az\"));\nassert.throws(TypeError,()=>proto.exec(\"s\"));"

theorem failed_brand : checked r#"const proto = RegExp.prototype;
let refs = "Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match)," +
  "global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices," +
  "flags,source,constructor,exec,compile,test,toString";
if (Object.prototype.toSource) { refs = "legacy," + refs; }
if (Symbol.matchAll) { refs += ",Symbol(Symbol.matchAll)"; }
assert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(",").sort());
function pick(label) {
  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);
}
assert.sameValue(pick("hasIndices"),"");
assert.sameValue(pick("flags"),"");
assert.sameValue(pick("source"),"(?:)");
assert.sameValue(proto.toString(),"/(?:)/");
assert.throws(TypeError,()=>proto.compile("(","bad"));
assert.throws(TypeError,()=>proto.test("az"));
assert.throws(TypeError,()=>proto.exec("s"));"# = some false :=
  phased _ _ failed_brandInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def literal_slashesInput : Lex.Tokens × Program × Bool := surfaceWrong% "const proto = RegExp.prototype;\nlet refs = \"Symbol(Symbol.split),Symbol(Symbol.search),Symbol(Symbol.replace),Symbol(Symbol.match),\" +\n  \"global,sticky,unicode,unicodeSets,ignoreCase,multiline,dotAll,hasIndices,\" +\n  \"flags,source,constructor,exec,compile,test,toString\";\nif (Object.prototype.toSource) { refs = \"legacy,\" + refs; }\nif (Symbol.matchAll) { refs += \",Symbol(Symbol.matchAll)\"; }\nassert.compareArray(Reflect.ownKeys(proto).map(String).sort(),refs.split(\",\").sort());\nfunction pick(label) {\n  return Object.getOwnPropertyDescriptor(proto,label).get.call(proto);\n}\nassert.sameValue(pick(\"hasIndices\"),undefined);\nassert.sameValue(pick(\"flags\"),\"\");\nassert.sameValue(pick(\"source\"),\"(?:)\");\nassert.sameValue(proto.toString(),\"//\");\nassert.throws(TypeError,()=>proto.compile(\"(\",\"bad\"));\nassert.throws(TypeError,()=>proto.test(\"az\"));\nassert.throws(TypeError,()=>proto.exec(\"s\"));"

theorem literal_slashes : checked r#"const proto = RegExp.prototype;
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
assert.sameValue(proto.toString(),"//");
assert.throws(TypeError,()=>proto.compile("(","bad"));
assert.throws(TypeError,()=>proto.test("az"));
assert.throws(TypeError,()=>proto.exec("s"));"# = some false :=
  phased _ _ literal_slashesInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

#print axioms JsProof.Test262.RegExpPrototypeSurface.Wrong.missing_method
#print axioms JsProof.Test262.RegExpPrototypeSurface.Wrong.duplicate
#print axioms JsProof.Test262.RegExpPrototypeSurface.Wrong.failed_brand
#print axioms JsProof.Test262.RegExpPrototypeSurface.Wrong.literal_slashes

end JsProof.Test262.RegExpPrototypeSurface.Wrong
