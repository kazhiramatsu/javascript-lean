import assert from "node:assert/strict";
import { Script } from "node:vm";
import { traceHarness } from "./shadow-trace.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/constructor.js",{"sha256":"1f7238b1a9490b8ac0a36ef19eb9d202ff1a8c1c45c2193c779e1a9ff93c7568","kind":"new","probes":4,"profile":"shadowBaseCtor","features":["ShadowRealm","Reflect.construct"],"harness":["assert.js","sta.js","isConstructor.js"]}],
  ["test/built-ins/ShadowRealm/descriptor.js",{"sha256":"bf6684b1f7a1ebde4b168d610eaadae30711dfb391e009171110cbf4711304d8","kind":"global","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/extensibility.js",{"sha256":"0875760f447feed84f5692498b808e04c2cdabe80464daa44b47c172ca168e17","kind":"extensible","probes":1,"profile":"shadowBase","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/instance-extensibility.js",{"sha256":"a1df0614345300e1987c7d1e2ce8e3bc8611aabc9a57e84ebd808e8fc8810867","kind":"foo","probes":3,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/instance.js",{"sha256":"ba63ff80a770a3d7afb8bddc935400c132f75397742c7f3da5fc353e1a1ae818","kind":"pair","probes":4,"profile":"shadowBase","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/length.js",{"sha256":"f9f9229fcee85ceb0cab69709f4f35dd4fb5cb0ef7df2b816c6b319eb2c50f50","kind":"length","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/name.js",{"sha256":"a31218df426186bd03c4bbb7773e52697bd40763d30b3def0cadd528070b10b2","kind":"name","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/proto.js",{"sha256":"3463c0e980ba489986227f04f61cd4f583edbe6981bde10cadfdcd71755245e1","kind":"ctorParent","probes":1,"profile":"shadowBase","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/Symbol.toStringTag.js",{"sha256":"0da34fd8d5349e0500b526a17f8c70510aab71c2f96ec6f764dc6f1e01c617ca","kind":"tag","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm","Symbol.toStringTag"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/descriptor.js",{"sha256":"18b7af4caa32131e539ef7f8e8186ac0e94b9f30950f6567bbe8cb590894ea26","kind":"evaluate","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/length.js",{"sha256":"40daa2846b92fc3007b2486781ac6396ee4b60e654ea4cbd9ffc21c7dd8f949a","kind":"evaluateLength","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/name.js",{"sha256":"29ff82be0ac554894c27431d18420fb551b4316009107962d3a40abb3a472ffe","kind":"evaluateName","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/proto.js",{"sha256":"919977e82323586da27d3a49faecf0e805c2d24a5a2577ff252c67564725bf7c","kind":"evaluateParent","probes":1,"profile":"shadowBase","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/descriptor.js",{"sha256":"e3eb2d91b822145cfae58b0618789acb8e8582d3d654b09715742adf202aae6f","kind":"importValue","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/length.js",{"sha256":"fc81ac7220d5f229fa9dc5f76368d1266dec165339534b45e36c6db9a26526ee","kind":"importValueLength","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/name.js",{"sha256":"568a7ce11a96bce8bbcef9bf9d31e7727df082cffa587230260ffaa3ffa020a0","kind":"importValueName","probes":1,"profile":"shadowBaseProperty","features":["ShadowRealm"],"harness":["assert.js","sta.js","propertyHelper.js"]}],
  ["test/built-ins/ShadowRealm/prototype/importValue/proto.js",{"sha256":"8a4135114400cbfbaa72c8e221b585d7b496b1313e41412468fa5aa587678168","kind":"importValueParent","probes":1,"profile":"shadowBase","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/proto.js",{"sha256":"1573d3edd7e279e8c63f89017819c3fd13601fdf7377c79b57f5c4226556d3aa","kind":"protoParent","probes":1,"profile":"shadowBase","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);

const own = Object.getOwnPropertyDescriptor;
const parent = Object.getPrototypeOf;
const extensible = Object.isExtensible;

function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const ctor = ctx.ShadowRealm;
  const proto = ctor.prototype;
  const evalFn = proto.evaluate;
  const importFn = proto.importValue;
  const fnParent = ctx.Function.prototype;
  const objParent = ctx.Object.prototype;
  assert.equal(parent(ctor),fnParent);
  assert.equal(parent(proto),objParent);
  assert.equal(parent(evalFn),fnParent);
  assert.equal(parent(importFn),fnParent);
  const props = {
    global:[ctx,"ShadowRealm",ctor,true],
    tag:[proto,ctx.Symbol.toStringTag,"ShadowRealm",false],
    name:[ctor,"name","ShadowRealm",false],
    length:[ctor,"length",0,false],
    evaluate:[proto,"evaluate",evalFn,true],
    evaluateLength:[evalFn,"length",1,false],
    evaluateName:[evalFn,"name","evaluate",false],
    importValue:[proto,"importValue",importFn,true],
    importValueLength:[importFn,"length",2,false],
    importValueName:[importFn,"name","importValue",false],
  };
  const prop = props[kind];
  if (prop) {
    const [target,key,value,writable] = prop;
    const d = own(target,key);
    assert.ok(d && d.value === value && d.writable === writable);
    assert.equal(d.enumerable,false);
    assert.equal(d.configurable,true);
  }
  const finish = trace && traceHarness(ctx);
  const result = execute(ctx);
  let order = ["sameValue"];
  let target, key;
  if (prop || kind === "foo") {
    assert.equal(result,true);
    if (prop) {
      [target,key] = prop;
      order = ["verifyProperty"];
    } else {
      target = new Script("realm").runInContext(ctx,{timeout:1000});
      key = "foo";
      assert.equal(parent(target),proto);
      assert.equal(extensible(target),true);
      order = ["assert","assert","verifyProperty"];
    }
    assert.equal(own(target,key),undefined);
  } else if (kind === "new") {
    assert.equal(parent(result),proto);
    assert.equal(extensible(result),true);
    order = ["sameValue","isConstructor","assert","sameValue"];
  } else {
    assert.equal(result,undefined);
    if (kind === "pair") {
      assert.notEqual(ctx.realm,ctx.otherRealm);
      assert.equal(parent(ctx.realm),proto);
      assert.equal(parent(ctx.otherRealm),proto);
      order = ["sameValue","assert","sameValue","notSameValue"];
    } else if (kind === "extensible") assert.equal(extensible(ctor),true);
    else assert.ok(["ctorParent","protoParent","evaluateParent","importValueParent"].includes(kind));
  }
  if (!finish) return;
  const events = finish(record,order);
  if (kind === "new") {
    assert.equal(events[1].args[0],ctor);
    assert.equal(events[1].result,true);
  }
  if (prop || kind === "foo") {
    const [holder,name,attributes] = events.at(-1).args;
    assert.equal(holder,target);
    assert.equal(name,key);
    assert.equal(attributes.enumerable,false);
    assert.equal(attributes.configurable,true);
    assert.equal(attributes.writable,prop ? prop[3] : true);
    if (kind === "foo") assert.equal(attributes.value,"bar");
    else if (!attributes.writable) assert.equal(attributes.value,prop[2]);
  }
}
export const shadowBase = {cases,observe};
