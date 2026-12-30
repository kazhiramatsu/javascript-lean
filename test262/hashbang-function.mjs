import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/comments/hashbang/function-constructor.js",{"sha256":"7ae57d1047e3fab441abb44cbb8cdad830ee2dff5a048db126f64d8868305197","kind":"syntax","probes":16,"profile":"hashbangFunction","dynamic":true}],
]);

const profiles = new Map([
  ["hashbangFunction",{flags:[],modes:["sloppy","strict"]}],
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

const names = ["Function","AsyncFunction","GeneratorFunction","AsyncGeneratorFunction"];
const labels = [" Call argument"," Call body"," Construct argument"," Construct body"];

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const { path } = row;
  const initial = Reflect.ownKeys(ctx);
  const Syntax = ctx.SyntaxError;
  const constructors = new Script(`[
    Function,(async function(){}).constructor,
    (function*(){}).constructor,(async function*(){}).constructor
  ]`).runInContext(ctx,{timeout:1000});
  const messages = [];
  for (let k=0;k<names.length;k++) {
    assert.equal(constructors[k].name,names[k],path);
    for (const label of labels) messages.push(names[k]+label);
  }
  assert.equal(messages.length,spec.probes,path);
  const noError = noFailure(ctx,path);
  const caught = new Set();
  let i=0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(target,self,args) {
      assert.equal(args.length,3,path);
      assert.ok(i < messages.length,path);
      const [type,callback,message] = args;
      assert.equal(type,Syntax,path);
      assert.equal(typeof callback,"function",path);
      assert.equal(message,messages[i++],path);
      let seen = 0;
      const checked = new Proxy(callback,{
        apply(fn,thisArg,params) {
          assert.equal(++seen,1,path);
          assert.equal(params.length,0,path);
          try {
            return Reflect.apply(fn,thisArg,params);
          } catch (err) {
            assert.equal(Object.getPrototypeOf(err),Syntax.prototype,path);
            assert.equal(err.constructor,Syntax,path);
            assert.equal(caught.has(err),false,path);
            caught.add(err);
            throw err;
          }
        },
      });
      const result = Reflect.apply(target,self,[type,checked,message]);
      assert.equal(result,undefined,path);
      assert.equal(seen,1,path);
      assert.equal(caught.size,i,path);
      return result;
    }
  });
  return result => {
    noError();
    assert.equal(i,spec.probes,path);
    assert.equal(caught.size,i,path);
    assert.equal(result,undefined,path);
    const held = new Script("[Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction]")
      .runInContext(ctx,{timeout:1000});
    for (let k=0;k<names.length;k++) assert.equal(held[k],constructors[k],path);
    assert.deepEqual(Reflect.ownKeys(ctx),initial,path);
  };
}
export const hashbangFunction = makeObserver(cases,monitor);
