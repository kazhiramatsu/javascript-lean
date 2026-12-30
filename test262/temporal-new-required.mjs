import assert from "node:assert/strict";
import { Script } from "node:vm";

const names = ["Duration","Instant","PlainDate","PlainDateTime","PlainMonthDay",
  "PlainTime","PlainYearMonth","ZonedDateTime"];
const sites = new Map(names.map(family=>[
  "test/built-ins/Temporal/" + family + "/constructor.js",
  {family,features:["Temporal"],profile:"temporalNewRequired"},
]));
export const newRequiredSite = path => sites.get(path);

const realm = new Script("({T:Temporal,A:assert,E:TypeError})");
export function observeNewRequired({path},script,ctx) {
  const {family} = sites.get(path);
  const {T,A,E} = realm.runInContext(ctx,{timeout:1000});
  const phases = [];
  let fault;
  T[family] = new Proxy(T[family],{
    construct() { assert.fail(path); },
    apply(fn,receiver,args) {
      phases.push("call");
      assert.equal(receiver,T,path);
      assert.ok(Array.from(args).every(x=>typeof x === "bigint" ||
        typeof x === "string" || Number.isSafeInteger(x) || x === undefined),path);
      try {
        Reflect.apply(fn,receiver,args);
      } catch (err) {
        assert.equal(Object.getPrototypeOf(err),E.prototype,path);
        assert.equal(err.constructor,E,path);
        phases.push("throw");
        fault = err;
        throw err;
      }
      assert.fail(path);
    },
  });
  A.throws = new Proxy(A.throws,{apply(fn,receiver,args) {
    phases.push("assert");
    assert.equal(receiver,A,path);
    assert.equal(args[0],E,path);
    assert.equal(typeof args[1],"function",path);
    const result = Reflect.apply(fn,receiver,args);
    assert.ok(fault,path);
    phases.push("caught");
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual(phases,["assert","call","throw","caught"],path);
}
