import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";

import { orderedThrows } from "./eval-syntax.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/new.target-arrow.js",{"sha256":"f4f87a8934f2abb35fc800c788c2f704a4c813ae02056855bb4ebea084766a7b","kind":"arrowTarget","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/new.target-fn.js",{"sha256":"caf493999aba1d7f116bb61b6fa1c13ef1f494ec7e03f40a92c50fd323e6014f","kind":"construct","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/new.target.js",{"sha256":"8c7e31f484901cc2ace831c3a84bde7d1ae1062b5a3f0bab1b06d5700c0f55d9","kind":"topTarget","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-call-arrow.js",{"sha256":"f8aab2032512c1e22f6ed141a07754a7b0f3d5cd568ca2275f701a79ce1816b4","kind":"arrowCall","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-call-fn.js",{"sha256":"514d375663b874b5a685899a039409ac755663af22ce6f9964c5f13ffb2a7cad","kind":"executed","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-call-method.js",{"sha256":"0c44c2c17aeeb1c41639c5841b252752451d77eec35c444e3142efaf79b14218","kind":"evaluatedArg","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-call.js",{"sha256":"c869b7b219841caa953d8b1fd55947e9869ff342fcad4aa4b3621191f60d9cd3","kind":"topCall","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-prop-arrow.js",{"sha256":"29c39bac7a39dbaa195b122b94915499c9507423ac17dd3f1d25976b8d97ae10","kind":"arrowProperty","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-prop-dot-no-home.js",{"sha256":"7e33cd7fd21c1417421835cd07b4c833b20f7422243ee0e3c9048b82eab171f7","kind":"ordinaryDot","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-prop-expr-no-home-no-eval.js",{"sha256":"50fc0222144738bb36ab8c107441efb77560bbabdd4eb290654e23eadcdba247","kind":"evaluated","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-prop-expr-no-home.js",{"sha256":"6d150e6296657a86d53d5cff1b8da78429c856885f03c4d29121fb10317e733b","kind":"ordinaryIndex","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-prop-method.js",{"sha256":"681dc9a1a2d545b77eea0d557c7c646535633a62b1da19794eeccbd3b9dfa8cf","kind":"prototype","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/super-prop.js",{"sha256":"37d0126e9ae3bea9d7bdfd6485bbd6caba47d49479fc7bb2ebce0990f6a9824b","kind":"topProperty","profile":"evalMeta","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/new.target.js",{"sha256":"4b0dd1f11e227037535c7ab2ed79ae4f944dd5ecc07a99927eb9764fa8f3128c","kind":"indirectTarget","profile":"evalMeta","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/super-call.js",{"sha256":"4baabff3c6ce8406859b307ce3be9fe749b0de309592752b1291161bbb63f480","kind":"indirectCall","profile":"evalMeta","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/super-prop.js",{"sha256":"5ba3d03202aa5882f062f517b653a4813c0395238af3b43d6e8eab41d4d06398","kind":"indirectProperty","profile":"evalMeta","dynamic":true,"direct":false}],
]);

const profiles = new Map([["evalMeta",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

const names = ["f","caught","executed","evaluated","evaluatedArg","obj","o","getNewTarget",
  "newTarget","superProp"];
function inspect(ctx,path,{kind,direct},extra) {
  const clean = noFailure(ctx,path);
  const evaluation = ctx.eval, Expected = ctx.SyntaxError, obj = ctx.Object;
  const syntaxProto = Expected.prototype, objProto = obj.prototype, fnProto = ctx.Function.prototype;
  const target = kind === "construct", parent = kind === "prototype";
  const helper = kind === "executed" || kind === "evaluatedArg";
  const flag = helper || kind === "evaluated";
  const caught = !flag && !target && !parent;
  const errors = [], throughEval = [];
  let count = 0, changed = 0, completedThrows = 0;
  for (const name of names) assert.equal(name in ctx,false,path);
  function remember(e) {
    assert.equal(Object.getPrototypeOf(e),syntaxProto,path);
    assert.equal(e.constructor,Expected,path);
    assert.equal(errors.includes(e),false,path);
    errors.push(e);
  }
  const throws = orderedThrows(ctx,path,Expected,e => {
    assert.ok(helper,path);
    assert.equal(ctx[kind],false,path);
    remember(e);
    completedThrows++;
  });
  function actual(args,...expected) {
    assert.equal(args.length,expected.length,path);
    for (let i=0;i<args.length;i++) assert.equal(args[i],expected[i],path);
  }
  let method;
  if (parent) {
    obj.setPrototypeOf = new Proxy(obj.setPrototypeOf,{apply(fn,self,args) {
      assert.equal(self,obj,path);
      assert.equal(count,1,path);
      assert.equal(changed++,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.o,path);
      assert.equal(Object.getPrototypeOf(ctx.o),objProto,path);
      assert.equal(Object.getPrototypeOf(args[1]),objProto,path);
      expectData(path,args[1],"test262",262,true,true,true);
      method = ctx.o.method;
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,ctx.o,path);
      assert.equal(Object.getPrototypeOf(ctx.o),args[1],path);
      return result;
    }});
  }
  if (extra) {
    assert.equal(direct,false,path);
    ctx.eval = new Proxy(evaluation,{apply(fn,self,args) {
      assert.equal(self,undefined,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      assert.equal(ctx.caught,throughEval.length === 0 ? undefined : null,path);
      try { return Reflect.apply(fn,self,args); }
      catch (e) { throughEval.push(e); throw e; }
    }});
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    if (caught) {
      const i = Math.floor(count / 2);
      const label = i === 0 ? "global" : "function";
      if (count % 2 === 0) {
        remember(ctx.caught);
        if (extra) assert.equal(ctx.caught,throughEval[i],path);
        actual(args,"object","object",...(direct ? [] : ["object value thrown ("+label+" code)"]));
      } else {
        assert.equal(ctx.caught,errors[i],path);
        actual(args,Expected,Expected,...(direct ? [] : ["SyntaxError thrown ("+label+" code)"]));
      }
    } else if (flag) {
      assert.equal(completedThrows,Number(helper),path);
      assert.equal(ctx[kind],false,path);
      actual(args,false,false,...(kind === "evaluatedArg" ? ["did not perform ArgumentsListEvaluation"] : []));
    } else if (target) {
      const v = count === 0 ? undefined : ctx.getNewTarget;
      actual(args,v,v);
      assert.equal(ctx.newTarget,v,path);
    } else {
      assert.equal(changed,count,path);
      const v = count === 0 ? undefined : 262;
      actual(args,v,v);
      assert.equal(ctx.superProp,v,path);
      expectData(path,ctx.o,"test262",null,true,true,true);
      if (count === 1) assert.equal(ctx.o.method,method,path);
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    count++;
    return result;
  }});
  return result => {
    clean();
    throws(Number(helper));
    assert.equal(count,flag ? 1 : direct ? 2 : 4,path);
    assert.equal(result,undefined,path);
    assert.equal(errors.length,caught ? (direct ? 1 : 2) : Number(helper),path);
    if (extra) assert.equal(throughEval.length,2,path);
    else assert.equal(ctx.eval,evaluation,path);
    const expected = new Map();
    const callable = (fn,name,ordinary) => {
      assert.equal(typeof fn,"function",path);
      assert.equal(Object.getPrototypeOf(fn),fnProto,path);
      expectData(path,fn,"name",name,false,false,true);
      expectData(path,fn,"length",0,false,false,true);
      assert.equal(Object.hasOwn(fn,"prototype"),ordinary,path);
    };
    if (caught) expected.set("caught",errors.at(-1));
    if (flag) expected.set(kind,false);
    if (target) {
      callable(ctx.getNewTarget,"getNewTarget",true);
      expected.set("getNewTarget",ctx.getNewTarget);
      expected.set("newTarget",ctx.getNewTarget);
    }
    if (parent || kind === "evaluatedArg") {
      const name = parent ? "o" : "obj";
      const receiver = ctx[name];
      callable(receiver.method,"method",false);
      expectData(path,receiver,"method",receiver.method,true,true,true);
      expected.set(name,receiver);
      if (parent) {
        expected.set("superProp",262);
        assert.equal(changed,1,path);
        expectData(path,Object.getPrototypeOf(receiver),"test262",262,true,true,true);
      }
    }
    if (kind.startsWith("arrow") || kind.startsWith("ordinary") ||
        kind === "executed" || kind === "evaluated") {
      callable(ctx.f,"f",!kind.startsWith("arrow"));
      expected.set("f",ctx.f);
    }
    for (const key of names) {
      if (expected.has(key)) expectData(path,ctx,key,expected.get(key),true,true,false);
      else assert.equal(key in ctx,false,path);
    }
  };
}
function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const done = inspect(ctx,row.path,spec,false);
  return result => {
    done(result);
    if (!spec.direct) trace(row,mode,spec,source,other => inspect(other,row.path,spec,true));
  };
}
export const evalMeta = makeObserver(cases,monitor);
