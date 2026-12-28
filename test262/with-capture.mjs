import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/variable/binding-resolution.js",{"sha256":"9afe8b6819631896698a0552df50d750ddfa6803429ed99c6d8b13b8680cee79","kind":"recreate","probes":2}],
  ["test/language/statements/with/12.10-0-1.js",{"sha256":"5ab81464a5f21ca1ab65a7bccd96748f5e7a47f253883a3281d41c3e93db7e5a","kind":"before","probes":1}],
  ["test/language/statements/with/12.10-0-10.js",{"sha256":"d8e6a9906c33cd2734470fc7720defc91f7cfd29bae708138c87bcb3133baea8","kind":"argument","probes":1}],
  ["test/language/statements/with/12.10-0-11.js",{"sha256":"23578fffc61ad37d21782bbbd7576f9e031d0d7205273482e3e6eead5ebf75ea","kind":"inner","probes":1}],
  ["test/language/statements/with/12.10-0-12.js",{"sha256":"e6a5a95872b1abdd544bd605493f2d76b959ae337f3d0e647f13bbdcd3e427fa","kind":"property","probes":1}],
  ["test/language/statements/with/12.10-0-3.js",{"sha256":"74b9cbc531571d15b6009123955a92bf96332e3d351d4ef2faa769e0bf9b6e72","kind":"inside","probes":1}],
  ["test/language/statements/with/12.10-0-7.js",{"sha256":"a72635dc43d55c02f7af51ee141487daf9f0daa52c00e8541a2ba8a490538b2c","kind":"unbound","probes":1}],
  ["test/language/statements/with/12.10-0-9.js",{"sha256":"5a3f96ea43526c648681690f0b7f919252455a861dc278841ddd8b3576bd4f46","kind":"outer","probes":1}],
  ["test/language/statements/with/12.10-2-1.js",{"sha256":"83feba938e1cc0f631da4bd7108d105ae01718713b2ce6b439f61cda22b9e5d3","kind":"boxedNumber","probes":1}],
  ["test/language/statements/with/12.10-2-2.js",{"sha256":"6209ef8f0922ee2b33b7b252937e006f8ab28f30536e1db53a07e1edb332f3b8","kind":"boxedFlag","probes":1}],
  ["test/language/statements/with/12.10-2-3.js",{"sha256":"ec2a09ddd072d06a598978a204a790a4fccf221bbb9bfd81a3e02019edf53738","kind":"boxedText","probes":1}],
  ["test/language/statements/with/12.10-2-4.js",{"sha256":"c82a7ad06b9a182095114e1d63eadad3e7625d4e8e36eb082d6d40d7701406fc","kind":"undefined","probes":0}],
  ["test/language/statements/with/12.10-2-5.js",{"sha256":"48ee9134b2a911c66e650e241baded121166f76a3af0062e07c68b217af55851","kind":"null","probes":0}],
  ["test/language/statements/with/12.10-7-1.js",{"sha256":"9cd6c0b100b9af771e4930c14eeff22b7e7d6b20326c49eb97bacfdc12a5bdb7","kind":"abrupt","probes":2}],
  ["test/language/statements/with/scope-var-close.js",{"sha256":"697791a34415b3fa128cc4a2361c3de9d06ce9b599aca9d26bcb46e2eb9df73d","kind":"close","probes":2}],
  ["test/language/statements/with/scope-var-open.js",{"sha256":"59ed9f1509259ae4296f32a82dfaef31d1d05b9db449bec9253b19ca16f80e2c","kind":"open","probes":3}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "withCaptureEval" && spec?.kind === "open" &&
    spec.sha256 === row.sha256;
}

export function verifyEval(row,profile,harness) {
  if (profile !== "withCaptureEval") return false;
  assert.ok(permitsEval(row,profile),row.path);
  assert.deepEqual(row.flags,["noStrict"],row.path);
  assert.deepEqual(row.modes,["sloppy"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,[...helpers.keys()],row.path);
  for (const [name,digest] of helpers) {
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),digest,name);
  }
  return true;
}

function assertions(kind) {
  switch (kind) {
    case "recreate": return [[true,true],[undefined,undefined]];
    case "before": return [["12.10-0-1","12.10-0-1","f()"]];
    case "inside": return [["12.10-0-3 after","12.10-0-3 after","f()"]];
    case "argument": case "inner": case "property": case "outer":
    case "boxedNumber": case "boxedFlag": case "boxedText": return [[42,42]];
    case "unbound": case "null": case "undefined": return [];
    case "abrupt": return [[1,1,"a"],[3,3,"o.a"]];
    case "close": return [[1,1,"reference from statement body"],[2,2,"reference following statement"]];
    case "open": return [[1,1,"reference preceding statement"],[1,1,"reference from expression"],
      [3,3,"reference from statement body"]];
    default: assert.fail(kind);
  }
}

function witnessNullish(row,mode,spec,source) {
  // Retain the original realm's untouched instanceof. This extra run
  // counts the constructor check around the genuine native intrinsic.
  instrument(row,mode,spec,source,ctx => {
    const ctor = ctx.TypeError;
    const hasInstance = ctor[Symbol.hasInstance];
    const proto = ctor.prototype;
    let count = 0;
    Object.defineProperty(ctor,Symbol.hasInstance,{value(value) {
      assert.equal(++count,1,row.path);
      assert.equal(this,ctor,row.path);
      assert.equal(Object.getPrototypeOf(value),proto,row.path);
      return Reflect.apply(hasInstance,ctor,[value]);
    }});
    return result => {
      assert.equal(result,undefined,row.path);
      assert.equal(count,1,row.path);
      assert.equal("x" in ctx,false,row.path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  const globals = ["a","o","obj","test262id","foo","f","x","prop","e","innerf",
    "probeBefore","probeExpr","probeBody","_","objectRecord"];
  for (const name of globals) assert.equal(name in ctx,false,path);
  const evaluator = ctx.eval;
  const objectProto = ctx.Object.prototype;
  const functionProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  const expected = assertions(spec.kind);
  const seen = sameChecks(ctx,path,expected);
  let bare = 0;
  if (spec.kind === "unbound") {
    ctx.assert = new Proxy(ctx.assert,{
      apply(fn,receiver,args) {
        assert.equal(++bare,1,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],true,path);
        return Reflect.apply(fn,receiver,args);
      },
    });
  }
  return result => {
    clean();
    seen();
    assert.equal(expected.length + bare,spec.probes,path);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    const final = new Map();
    function slot(name,value) {
      final.set(name,value);
    }
    function fn(name,arity) {
      const f = ctx[name];
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),functionProto,path);
      assert.equal(f.name,name,path);
      assert.equal(f.length,arity,path);
      slot(name,f);
    }
    function holder(name,fields) {
      const o = ctx[name];
      assert.equal(Object.getPrototypeOf(o),objectProto,path);
      assert.deepEqual(Reflect.ownKeys(o),Object.keys(fields),path);
      for (const [key,value] of Object.entries(fields)) {
        const d = Object.getOwnPropertyDescriptor(o,key);
        assert.ok(d && d.writable && d.configurable && d.enumerable,path);
        assert.equal(d.value,value,path);
      }
      slot(name,o);
    }
    switch (spec.kind) {
      case "recreate":
        holder("obj",{test262id:true});
        slot("test262id",undefined);
        break;
      case "before":
        fn("f",0);holder("o",{});slot("foo","12.10-0-1");
        break;
      case "inside":
        fn("f",0);holder("o",{prop:"12.10-0-3 after"});
        break;
      case "argument": case "inner": case "property": case "outer":
        fn("f",1);
        break;
      case "unbound": holder("o",{foo:42});break;
      case "boxedNumber": slot("o",2);slot("foo",42);break;
      case "boxedFlag": slot("o",true);slot("foo",42);break;
      case "boxedText": slot("o","str");slot("foo",42);break;
      case "null": case "undefined": witnessNullish(row,mode,spec,source);break;
      case "abrupt": slot("a",1);holder("o",{a:3});break;
      case "close": fn("probeBody",0);slot("x",2);slot("_",ctx.probeBody);break;
      case "open":
        fn("probeBefore",0);fn("probeExpr",0);fn("probeBody",0);
        slot("x",1);slot("_",ctx.probeBody);holder("objectRecord",{x:3});
        assert.equal(new Set([ctx.probeBefore,ctx.probeExpr,ctx.probeBody]).size,3,path);
        break;
      default: assert.fail(path);
    }
    bindings(ctx,path,globals,final);
  };
}

export const withCapture = makeObserver(new Map(
  [...cases].filter(([,spec]) => spec.kind !== "open")
),monitor);
export const withCaptureEval = makeObserver(new Map(
  [...cases].filter(([,spec]) => spec.kind === "open")
),monitor);
