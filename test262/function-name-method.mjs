import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { sha256 } from "./inventory.mjs";

const path = "test/staging/sm/Function/function-name-method.js";
const profile = "functionNameMethod";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"0cfd025d32c690f5c8029ea769da91edf5c39498f3da3a784ba43e3159cfaf10"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:[], modes:["sloppy","strict"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// Digests of argument strings in direct-call order. Leave the eval
// reference untouched. Only the pinned original Script evaluates them.
const manifest = [
  "d2e200c0285dc2190abc75f2c4b5f42bf265bb62e9267382e27033b8fd3cd29a",
  "5d5852c630cf4b53f9bb733e7d0642236060010488c416638cd2c6d4ac415092",
  "09c4fb07c70c558cfc333703a3f4311863f20e1b0901e7c3595401efdee44117",
  "8bf1e447d5a9114589c473afccc3a1ed3a61a8a3f0f5bd5afb9dff44c467de51",
  "a61a1b240585e60eceaf7729eaf17aa75390458403ad320b40f827984715b550",
  "29a496ad87fbf41fb58063acdfbf1cd0fa61e6b2a90ec99782902851798af369",
  "a9f1f3f1ba3010e59d26de5cca0fd76a37d8466f0da2e743ef4f7de0f5bfb24a",
  "c1872a5e6fdce3cfd821503ae359a72508c538c20843eee7f66006b96f5bbf64",
  "9613c2b79eab287a4ca77ad8b8e35ffacc2395c38ffcd254e2863ba2be8cb4c0",
  "09ce55849e032f415f9fc2a09e0a9ef8e6bb5e1e69fe32caea847a654a94bc0c",
  "23dd83c171acbd62cd05e501b5e75dd64c2b60c40236e6f602e886fbc03fe351",
  "30166151628581fa7bbb5bd38813e72352da0b78a9d6b4508fb1ff03e91ac578",
  "41c326ba77f31f61c5612593dec873797815c9d98084294deadfa87c1c4052d2",
  "2fcaadbb42aecb3e2c7557c48f85ec4f7ed03c2bde45ea5de9d62578c379afb4",
  "fcbaa7ce1ed1e37cab60b370bd5e9b10d1d414d6009d60b1bdadd1a8e64c6d95"
];
const plans = [["","",false],["*","",false],["async","",false],["get","",false],["set","",false],["","class",true],["*","class",true],["async","class",true],["get","class",true],["set","class",true],["static","class",false],["static *","class",false],["static async","class",false],["static get","class",false],["static set","class",false]];
const titles = ["prop","literal","","5","[Symbol.iterator]","[foo]","[]","","/a/"];

function channel(prefix) {
  if (prefix === "get" || prefix === "static get") return "get";
  if (prefix === "set" || prefix === "static set") return "set";
  return "value";
}

function verifyPlan(source) {
  const calls = [...source.matchAll(/^testMethod\("([^"]*)"(?:, "(class)"(, true)?)?\);$/gm)]
    .map(([,s,h,p])=>[s,h ?? "",Boolean(p)]);
  assert.deepEqual(calls,plans,path);
  const bodies = [...source.matchAll(/eval\(\x60([^\x60]*)\x60\)/g)];
  assert.equal(bodies.length,1,path);
  const body = bodies[0][1];
  const actual = calls.map(([prefix,classPrefix])=>{
    const args = {prefix,classPrefix,param:channel(prefix)==="set" ? "v" : "",
      sep:classPrefix ? "" : ","};
    const used = new Map();
    const expansion = body.replace(/\x24\{([A-Za-z]+)\}/g,(_,key)=>{
      assert.ok(Object.hasOwn(args,key),path);
      used.set(key,(used.get(key) ?? 0)+1);
      return args[key];
    });
    assert.deepEqual(Object.fromEntries(used),{classPrefix:1,prefix:9,param:9,sep:9},path);
    assert.equal(expansion.includes("$"),false,path);
    return sha256(expansion);
  });
  assert.deepEqual(actual,manifest,path);
}

export const functionNameMethod = makeObserver(cases,(ctx,row,mode,site,source)=>{
  gate.requireSource(row,site,source);
  verifyPlan(source);
  const pattern = new ctx.RegExp("a");
  assert.equal(pattern.source,"a",path);
  assert.equal(ctx.String(pattern),"/a/",path);
  const direct = ctx.eval;
  const expected = plans.flatMap(([prefix])=>titles.map(s=>{
    const field = channel(prefix);
    const title = field==="value" ? s : field+" "+s;
    return [title,title];
  }));
  const finish = sameChecks(ctx,path,expected);
  const targets = new Set();
  const selected = new Set();
  const descriptor = ctx.Object.getOwnPropertyDescriptor;
  let receiver, count = 0;
  ctx.Object.getOwnPropertyDescriptor = new Proxy(descriptor,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      const original = Array.from(args);
      assert.equal(original.length,2,path);
      const [obj,name] = original;
      const i = Math.floor(count/titles.length);
      const j = count%titles.length;
      assert.ok(i<plans.length,path);
      const [prefix,head,instance] = plans[i];
      if (j===0) {
        assert.equal(targets.has(obj),false,path);
        targets.add(obj);
        receiver = obj;
        if (!head) {
          assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
          assert.equal(Object.hasOwn(obj,"constructor"),false,path);
        } else if (instance) {
          assert.equal(Object.hasOwn(obj,"constructor"),true,path);
          assert.equal(obj.constructor.prototype,obj,path);
        } else {
          assert.equal(typeof obj,"function",path);
          assert.equal(obj.prototype.constructor,obj,path);
        }
      }
      assert.equal(obj,receiver,path);
      if (j===8) {
        assert.equal(Object.getPrototypeOf(name),ctx.RegExp.prototype,path);
        assert.equal(ctx.String(name),"/a/",path);
      } else {
        assert.equal(name,["prop","literal","",5,ctx.Symbol.iterator,
          ctx.fooSymbol,ctx.emptySymbol,ctx.undefSymbol][j],path);
      }
      const result = Reflect.apply(fn,self,original);
      const field = channel(prefix);
      assert.equal(result.enumerable,!head,path);
      assert.equal(result.configurable,true,path);
      if (field==="value") assert.equal(result.writable,true,path);
      else assert.equal(result[field==="get" ? "set" : "get"],undefined,path);
      const method = result[field];
      assert.equal(typeof method,"function",path);
      assert.equal(method.name,expected[count][0],path);
      assert.equal(method.length,field==="set" ? 1 : 0,path);
      assert.equal(selected.has(method),false,path);
      selected.add(method);
      count++;
      return result;
    }
  });
  return result=>{
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.equal(targets.size,15,path);
    assert.equal(selected.size,135,path);
    assert.equal(count,expected.length,path);
  };
});
