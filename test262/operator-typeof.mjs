import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/typeof/bigint.js",{"sha256":"7e1c465bc39b37b26cf166c48cca85ec5d5e002cdc159664a71816b59d7f520a","profile":"operatorTypeof","kind":"bigint","probes":6}],
  ["test/language/expressions/typeof/built-in-exotic-objects-no-call.js",{"sha256":"a6e22f488ac535ec98c3f3b5e92a505a5d230abdda4587f0c2015e28d9fbca2d","profile":"operatorTypeof","kind":"objects","probes":9}],
  ["test/language/expressions/typeof/built-in-functions.js",{"sha256":"fe6022944c88dac85aa702a24c85e3b41ccdd994e818ff37478323a8c89a3e45","profile":"operatorTypeof","kind":"builtin","probes":2}],
  ["test/language/expressions/typeof/built-in-ordinary-objects-no-call.js",{"sha256":"a559a1e5deffd5b93c2bdad45fa7405fc661795fc7166c55db4765437e4c0aa7","profile":"operatorTypeof","kind":"ordinary","probes":2}],
  ["test/language/expressions/typeof/native-call.js",{"sha256":"158f4e7bccbd04adbcec565fda7a1c5e2d70d65ef1f008c6d0ebe4d08d96dd97","profile":"operatorTypeofFunction","kind":"function","probes":9,"dynamic":true}],
  ["test/language/expressions/typeof/null.js",{"sha256":"2bb094c32dc547b82f3d04822738eff0605949f11938328d6a1e94ccf881660b","profile":"operatorTypeof","kind":"null","probes":2}],
  ["test/language/expressions/typeof/number.js",{"sha256":"5d4846b2e65c52096b969da144e7887af0c5ada96414281d98e168af14924c83","profile":"operatorTypeof","kind":"number","probes":5}],
  ["test/language/expressions/typeof/proxy.js",{"sha256":"1018c53ec72e4203ed8efd1300fb438a15f00d3d0b21383a86800762ae411dde","profile":"operatorTypeof","kind":"proxy","probes":4}],
  ["test/language/expressions/typeof/string.js",{"sha256":"b06b582347220d7a5b830359b1696980f8d4a23b7d14f6bee7409bf9b8c06872","profile":"operatorTypeof","kind":"string","probes":6}],
]);

const profiles = new Map([
  ["operatorTypeof",{flags:[],modes:["sloppy","strict"]}],
  ["operatorTypeofFunction",{flags:[],modes:["sloppy","strict"]}],
]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

const expected = new Map([
  ["bigint",[["bigint","typeof 0n === 'bigint'"],["bigint","typeof BigInt(0n) === 'bigint'"],["bigint","typeof BigInt(0) === 'bigint'"],["object","typeof Object(BigInt(0n)) === 'object'"],["object","typeof Object(BigInt(0)) === 'object'"],["object","typeof Object(0n) === 'object'"]]],
  ["objects",[["object","typeof this === \"object\""],["object","typeof new Object() === \"object\""],["object","typeof new Array() === \"object\""],["object","typeof new String() === \"object\""],["object","typeof new Boolean() === \"object\""],["object","typeof new Number() === \"object\""],["object","typeof new Date(0) === \"object\""],["object"," typeof new Error() === \"object\""],["object"," typeof new RegExp() === \"object\""]]],
  ["builtin",[["function","typeof Math.exp === \"function\""],["function","typeof parseInt === \"function\""]]],
  ["ordinary",[["object","typeof Math === \"object\""],["object","typeof Reflect === \"object\""]]],
  ["function",[["function","typeof new Function() === \"function\""],["function","typeof Function() === \"function\""],["function","typeof Object === \"function\""],["function","typeof String === \"function\""],["function","typeof Boolean === \"function\""],["function","typeof Number === \"function\""],["function","typeof Date === \"function\""],["function","typeof Error === \"function\""],["function","typeof RegExp === \"function\""]]],
  ["null",[["object","typeof null === \"object\""],["object","typeof RegExp(\"0\").exec(\"1\") === \"object\""]]],
  ["number",[["number","typeof 1 === \"number\""],["number","typeof NaN === \"number\""],["number","typeof Infinity === \"number\""],["number","typeof -Infinity === \"number\""],["number","typeof Math.PI === \"number\""]]],
  ["proxy",[["object"],["function"],["object"],["function"]]],
  ["string",[["string","typeof \"1\" === \"string\""],["string","typeof \"NaN\" === \"string\""],["string","typeof \"Infinity\" === \"string\""],["string","typeof \"\" === \"string\""],["string","typeof \"true\" === \"string\""],["string","typeof Date() === \"string\""]]],
]);

const revoked = new Script(`(() => {
  const dead = r => {
    try { Reflect.getPrototypeOf(r.proxy); }
    catch (e) { return Object.getPrototypeOf(e) === TypeError.prototype; }
    return false;
  };
  if (rp1 === rp2 || !dead(rp1) || !dead(rp2)) return false;
  if (typeof rp1.proxy !== "object" || typeof rp2.proxy !== "function") return false;
  try { rp2.proxy(); }
  catch (e) { return Object.getPrototypeOf(e) === TypeError.prototype; }
  return false;
})()`);

function significant(ctx,path,kind) {
  const events = [];
  const fnProto = ctx.Function.prototype;
  const originals = new Map();
  const wrap = (owner,key) => {
    const native = owner[key];
    originals.set(key,native);
    owner[key] = new Proxy(native,{
      apply(target,self,args) {
        const entry = {key,call:true,self,args:[...args]};
        events.push(entry);
        entry.value = Reflect.apply(target,self,args);
        return entry.value;
      },
      construct(target,args,newTarget) {
        const entry = {key,call:false,args:[...args]};
        events.push(entry);
        entry.value = Reflect.construct(target,args,newTarget);
        return entry.value;
      }
    });
  };
  const constructors = ["Object","Array","String","Boolean","Number","Date","Error","RegExp"];
  switch (kind) {
    case "objects":
      for (const key of constructors) wrap(ctx,key);
      break;
    case "bigint": wrap(ctx,"BigInt"); wrap(ctx,"Object"); break;
    case "function": wrap(ctx,"Function"); break;
    case "null": wrap(ctx.RegExp.prototype,"exec"); wrap(ctx,"RegExp"); break;
    case "string": wrap(ctx,"Date"); break;
    default: assert.fail(path);
  }
  let at = 0;
  const step = (key,call,...args) => {
    const e = events[at++];
    assert.ok(e,path);
    assert.equal(e.key,key,path);
    assert.equal(e.call,call,path);
    assert.equal(e.args.length,args.length,path);
    for (let i=0;i<args.length;i++) assert.equal(e.args[i],args[i],path);
    return e;
  };
  const fresh = new Set();
  return value => {
    assert.equal(value,undefined,path);
    switch (kind) {
      case "objects":
        for (const key of constructors) {
          const args = key === "Date" ? [0] : [];
          const e = step(key,false,...args);
          assert.equal(typeof e.value,"object",path);
          assert.equal(Object.getPrototypeOf(e.value),originals.get(key).prototype,path);
          fresh.add(e.value);
        }
        assert.equal(fresh.size,constructors.length,path);
        break;
      case "bigint": {
        const zero = x => assert.equal(step("BigInt",true,x).value,0n,path);
        const box = () => {
          const o = step("Object",true,0n).value;
          assert.equal(Object.getPrototypeOf(o),originals.get("BigInt").prototype,path);
          assert.equal(Reflect.apply(originals.get("BigInt").prototype.valueOf,o,[]),0n,path);
          fresh.add(o);
        };
        zero(0n); zero(0); zero(0n); box(); zero(0); box(); box();
        assert.equal(fresh.size,3,path);
        break;
      }
      case "function":
        for (const call of [false,true]) {
          const fn = step("Function",call).value;
          assert.equal(typeof fn,"function",path);
          assert.equal(Object.getPrototypeOf(fn),fnProto,path);
          assert.equal(fn.length,0,path);
          fresh.add(fn);
        }
        assert.equal(fresh.size,2,path);
        break;
      case "null": {
        const rx = step("RegExp",true,"0").value;
        const out = step("exec",true,"1");
        assert.equal(out.self,rx,path);
        assert.equal(out.value,null,path);
        break;
      }
      case "string": assert.equal(typeof step("Date",true).value,"string",path); break;
    }
    assert.equal(events.length,at,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const probes = literalProbes(ctx,path);
  return value => {
    assert.equal(value,undefined,path);
    for (const site of expected.get(spec.kind)) probes.same(...site);
    probes.finish(spec.probes);
    if (spec.kind === "proxy") assert.equal(revoked.runInContext(ctx,{timeout:1000}),true,path);
    if (["objects","bigint","function","null","string"].includes(spec.kind))
      trace(row,mode,spec,source,t => significant(t,path,spec.kind));
  };
}
const profile = name => makeObserver(new Map([...cases].filter(([,v]) => v.profile === name)),monitor);
export const operatorTypeof = profile("operatorTypeof");
export const operatorTypeofFunction = profile("operatorTypeofFunction");
