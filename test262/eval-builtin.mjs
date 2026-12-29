import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/eval/length-enumerable.js",{"sha256":"c3c739ebb98009e3d097083878f63d08a8576c39d45621b8b1376de701496d52","kind":"enumerable","probes":2,"profile":"evalBuiltin"}],
  ["test/built-ins/eval/length-non-configurable.js",{"sha256":"2e37edc368e6f07350c6f06c5068314e3c3fe1e3c14dd8218236cc97d8903d1e","kind":"deletion","probes":3,"profile":"evalBuiltin"}],
  ["test/built-ins/eval/length-non-writable.js",{"sha256":"3aa86d7c86401849cd3e5f386e2b229eb466247fbec4ced5b4f40e2b6a2866e8","kind":"readonly","probes":2,"profile":"evalBuiltinProperty"}],
  ["test/built-ins/eval/length-value.js",{"sha256":"91798d1864c3c0ba1f60972912c3479e86bb1422f296c27aed041f984d5dcfb5","kind":"arity","probes":1,"profile":"evalBuiltin"}],
  ["test/built-ins/eval/no-construct.js",{"sha256":"4260b6ca46dd2d284e64a340c596822d99f5d4bcdfd437aa0a12c05e31c52ab3","kind":"new","probes":1,"profile":"evalBuiltin"}],
  ["test/built-ins/eval/no-proto.js",{"sha256":"3f812094f386cd2d6b20c86278321cbd1a952e414fe334f5ca752188efebf9fc","kind":"prototype","probes":1,"profile":"evalBuiltin"}],
  ["test/built-ins/eval/private-identifiers-not-empty.js",{"sha256":"c1ef5660f228ae115976c7281d12899c25795d422a53d152fe610b92cf84a2a1","kind":"private","probes":1,"profile":"evalBuiltinPrivate","dynamic":true}],
]);

const mode = {flags:[],modes:["sloppy","strict"]};
const main = pinned(cases,new Map([
  ["evalBuiltin",mode],
  ["evalBuiltinPrivate",mode],
]));
const property = pinned(cases,new Map([
  ["evalBuiltinProperty",{...mode,includes:["propertyHelper.js"]}],
]),new Map([...scripts,["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]]));
function gate(profile) {
  return profile === "evalBuiltinProperty" ? property : main;
}
export function permitsEval(row,profile) {
  return gate(profile).permitsEval(row,profile);
}
export function verifyEval(row,profile,harness) {
  return gate(profile).verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  gate(spec.profile).requireSource(row,spec,source);
}

function size(obj,value,path) {
  const d = Object.getOwnPropertyDescriptor(obj,"length");
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,false,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
}

function inspect(fn,proto,path,removed) {
  assert.equal(typeof fn,"function",path);
  assert.equal(fn.name,"eval",path);
  assert.equal(Object.getPrototypeOf(fn),proto,path);
  size(proto,0,path);
  if (removed) {
    assert.equal(Object.hasOwn(fn,"length"),false,path);
    assert.equal(fn.length,0,path);
  } else size(fn,1,path);
  assert.equal("prototype" in fn,false,path);
  assert.equal(fn.prototype,undefined,path);
  for (const key in fn) assert.fail(path+" unexpectedly enumerated "+key);
}

function readVar(ctx,key,value,path) {
  const d = Object.getOwnPropertyDescriptor(ctx,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(d.configurable,false,path);
}

function monitor(ctx,row,_mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const fn = ctx.eval;
  const proto = ctx.Function.prototype;
  const finish = noFailure(ctx,path);
  inspect(fn,proto,path,false);
  let count = 0;
  if (spec.kind === "enumerable") {
    assert.equal("p" in ctx,false,path);
    assert.equal("result" in ctx,false,path);
  } else if (spec.kind === "readonly") {
    assert.equal("x" in ctx,false,path);
    ctx.verifyNotWritable = new Proxy(ctx.verifyNotWritable,{
      apply(helper,self,args) {
        assert.equal(args.length,4,path);
        assert.equal(args[0],fn,path);
        assert.equal(args[1],"length",path);
        assert.equal(args[2],null,path);
        assert.equal(args[3],Infinity,path);
        readVar(ctx,"x",1,path);
        const result = Reflect.apply(helper,self,args);
        assert.equal(result,undefined,path);
        size(fn,1,path);
        count++;
        return result;
      }
    });
  } else if (spec.kind === "private") {
    const SyntaxErrorClass = ctx.SyntaxError;
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(helper,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[0],SyntaxErrorClass,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(typeof args[2],"string",path);
        const result = Reflect.apply(helper,self,args);
        assert.equal(result,undefined,path);
        count++;
        return result;
      }
    });
  }
  return output => {
    assert.equal(output,undefined,path);
    finish();
    assert.equal(ctx.eval,fn,path);
    inspect(fn,proto,path,spec.kind === "deletion");
    assert.equal(count,spec.kind === "readonly" || spec.kind === "private" ? 1 : 0,path);
    if (spec.kind === "enumerable") {
      assert.equal("p" in ctx,false,path);
      readVar(ctx,"result",true,path);
    } else if (spec.kind === "readonly") readVar(ctx,"x",1,path);
    else if (spec.kind === "private") assert.equal("o" in ctx,false,path);
    else if (spec.kind === "new") {
      // The original catch checks the exception if one is thrown. Also
      // demand that the built-in actually rejected construction.
      const rejected = new Script("(() => { try { new eval(); } catch (e) { return e; } })()")
        .runInContext(ctx,{timeout:1000});
      assert.equal(Object.getPrototypeOf(rejected),ctx.TypeError.prototype,path);
    }
  };
}

export const evalBuiltin = makeObserver(select(cases,"evalBuiltin"),monitor);
export const evalBuiltinProperty = makeObserver(select(cases,"evalBuiltinProperty"),monitor);
export const evalBuiltinPrivate = makeObserver(select(cases,"evalBuiltinPrivate"),monitor);
