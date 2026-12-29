import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Error/prototype/S15.11.3.1_A1_T1.js",{"sha256":"cce3fbb863b70ff6dbb0549593e932052ca5dd325e323aa1f2ce34fec0672be0","kind":"delete","probes":2,"profile":"errorPrototypeProperty"}],
  ["test/built-ins/Error/prototype/S15.11.3.1_A2_T1.js",{"sha256":"cdf9b4321c6d20ba4a955c8b9d4f0ab2bec05b9ea47226ee476996a8ff9604d7","kind":"enumerate","probes":3,"profile":"errorPrototype"}],
  ["test/built-ins/Error/prototype/S15.11.3.1_A3_T1.js",{"sha256":"13b9f6299861ee39a9350536938673282020ed19cbb9e9b5fb9198724d2d2bd2","kind":"write","probes":3,"profile":"errorPrototypeProperty"}],
  ["test/built-ins/Error/prototype/S15.11.3.1_A4_T1.js",{"sha256":"7498f5b524b8de6e08fbe77f1201692deaf443b8cccd3e7a22c0dbd21a376b7a","kind":"own","probes":1,"profile":"errorPrototype"}],
  ["test/built-ins/Error/prototype/S15.11.4_A1.js",{"sha256":"142a396d7a7e4c985516cc3866b5523ab6caa0ccc74d5dfd29bf4f49ffda6ef4","kind":"parent","probes":1,"profile":"errorPrototype"}],
  ["test/built-ins/Error/prototype/S15.11.4_A2.js",{"sha256":"c6f72a65acd711688556a9b677cce0087e1980b4394f10d033f50c67be9579ec","kind":"object","probes":1,"profile":"errorPrototype"}],
  ["test/built-ins/Error/prototype/S15.11.4_A3.js",{"sha256":"2f76b5decb77090a7e527faa0bcee44eb6aadc0001c0f6eb892f45642944bc7d","kind":"invoke","probes":1,"profile":"errorPrototype"}],
  ["test/built-ins/Error/prototype/constructor/S15.11.4.1_A1_T2.js",{"sha256":"631a132f931db59c0b8b9feeb49f60011c788fa81ab97047a6656b70115106c4","kind":"ctor","probes":5,"profile":"errorPrototype"}],
]);

const mode = {flags:[],modes:["sloppy","strict"]};
const main = pinned(cases,new Map([["errorPrototype",mode]]));
const property = pinned(cases,new Map([
  ["errorPrototypeProperty",{ ...mode, includes:["propertyHelper.js"] }],
]),new Map([...scripts,["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]]));
function gate(profile) {
  return profile === "errorPrototypeProperty" ? property : main;
}
export function verifyEval(row,profile,harness) {
  return gate(profile).verifyEval(row,profile,harness);
}
export function requireSource(row,spec,source) {
  gate(spec.profile).requireSource(row,spec,source);
}

function fixed(ErrorCtor,proto,path) {
  const d = Object.getOwnPropertyDescriptor(ErrorCtor,"prototype");
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,proto,path);
  assert.equal(d.writable,false,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,false,path);
  for (const k in ErrorCtor) assert.notEqual(k,"prototype",path);
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const E = ctx.Error, proto = E.prototype, root = ctx.Object.prototype;
  const original = proto.toString;
  const finish = noFailure(ctx,path);
  fixed(E,proto,path);
  const events = [];
  let internal = false;
  function assertion(tag) {
    return {
      apply(fn,self,args) {
        const out = Reflect.apply(fn,self,args);
        if (internal) return out;
        assert.equal(out,undefined,path);
        if (tag === "assert") assert.equal(args[0],true,path);
        if (tag === "same") assert.equal(args[0],args[1],path);
        if (tag === "throws") assert.equal(args[0],ctx.TypeError,path);
        events.push(tag);
        return out;
      }
    };
  }
  ctx.assert = new Proxy(ctx.assert,assertion("assert"));
  for (const [name,tag] of [["sameValue","same"],["notSameValue","different"],["throws","throws"]]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],assertion(tag));
  }
  if (spec.profile === "errorPrototypeProperty") {
    const remove = spec.kind === "delete";
    const name = remove ? "verifyNotConfigurable" : "verifyNotWritable";
    ctx[name] = new Proxy(ctx[name],{
      apply(fn,self,args) {
        assert.equal(args.length,remove ? 2 : 4,path);
        assert.equal(args[0],E,path);
        assert.equal(args[1],"prototype",path);
        if (!remove) {
          assert.equal(args[2],null,path);
          assert.equal(typeof args[3],"function",path);
        }
        internal = true;
        const result = Reflect.apply(fn,self,args);
        internal = false;
        fixed(E,proto,path);
        events.push(name);
        return result;
      }
    });
  }
  return out => {
    finish();
    assert.equal(out,undefined,path);
    fixed(E,proto,path);
    assert.equal(Object.getPrototypeOf(proto),root,path);
    assert.equal(proto.constructor,E,path);
    const replaced = spec.kind === "object" || spec.kind === "ctor";
    assert.equal(proto.toString,replaced ? root.toString : original,path);
    assert.equal(Reflect.apply(root.toString,proto,[]),"[object Object]",path);
    assert.equal(events.length,spec.probes,path);
    const expected = {
      delete:["verifyNotConfigurable",mode === "strict" ? "assert" : "same"],
      enumerate:["assert","assert","same"],write:["assert","verifyNotWritable","same"],
      own:["assert"],parent:["assert"],object:["same"],invoke:["throws"],
      ctor:["different","same","assert","same","same"]
    };
    assert.deepEqual(events,expected[spec.kind],path);
    if (spec.kind === "delete") assert.equal(ctx.proto,proto,path);
    if (spec.kind === "write") assert.equal(ctx.__obj,proto,path);
    if (spec.kind === "enumerate") assert.equal(ctx.cout,0,path);
    if (spec.kind === "object") assert.equal(ctx.__tostr,"[object Object]",path);
    if (spec.kind === "ctor") {
      assert.equal(ctx.constr,E,path);
      assert.equal(Object.getPrototypeOf(ctx.err),proto,path);
      assert.equal(ctx.err.valueOf(),ctx.err,path);
      assert.equal(ctx.err.toString(),"[object Error]",path);
    }
  };
}

export const errorPrototype = makeObserver(select(cases,"errorPrototype"),monitor);
export const errorPrototypeProperty = makeObserver(select(cases,"errorPrototypeProperty"),monitor);
