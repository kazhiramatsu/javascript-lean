import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { calendarFields } from "./temporal-factory-defaults.mjs";

const base = "test/built-ins/Temporal/Duration/";
const missing = [{month:11,day:3},{year:2019,month:11},{year:2019,day:3}];
const numbers = [1,20191101,-20191101,1234567890];
const forms = new Map([
  ["compare/relativeto-propertybag-invalid.js",["compare",null,missing]],
  ["prototype/round/relativeto-required-properties.js",["round","days",missing]],
  ["prototype/total/relativeto-must-have-required-properties.js",["total","months",[{}, {years:2020,month:1,day:1}]]],
  ["prototype/round/relativeto-number.js",["round","years",numbers]],
  ["prototype/total/relativeto-number.js",["total","days",numbers]],
]);

export function relativeShapeSite(path) {
  if (!path.startsWith(base)) return;
  const form = forms.get(path.slice(base.length));
  if (!form) return;
  const [method,unit,rows] = form;
  return {method,unit,rows,features:["Temporal"],profile:"temporalRelativeShape"};
}

const intrinsics = new Script("({D:Temporal.Duration,H:assert,E:TypeError,O:Object.prototype})");

export function observeRelativeShape({path},script,ctx) {
  const {method,unit,rows} = relativeShapeSite(path);
  const {D,H,E,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const compare = method === "compare", round = method === "round";
  const reads = round ? ["largestUnit","relativeTo"] : ["relativeTo"];
  const fields = calendarFields("ZonedDateTime");
  const fresh = new Set(), errors = new Set(), inputs = new Map();
  let inside = false, index = 0, caught, first, second;
  function check(bag,keys) {
    assert.equal(Object.getPrototypeOf(bag),O,path);
    assert.ok(!fresh.has(bag),path);
    fresh.add(bag);
    assert.deepEqual(Reflect.ownKeys(bag),keys,path);
    for (const key of keys) {
      const d = Object.getOwnPropertyDescriptor(bag,key);
      assert.ok(d.enumerable && d.writable && d.configurable,path);
    }
  }
  function stable(d) {
    assert.equal(Object.getPrototypeOf(d),D.prototype,path);
    if (inputs.has(d)) assert.equal(d.toString(),inputs.get(d),path);
    else inputs.set(d,d.toString());
  }
  wrap(compare ? D : D.prototype,method,(fn,self,args)=>{
    assert.ok(inside && !caught && index < rows.length,path);
    assert.equal(args.length,compare ? 3 : 1,path);
    if (compare) {
      assert.equal(self,D,path);
      assert.notEqual(args[0],args[1],path);
      if (index === 0) [first,second] = args;
      assert.equal(args[0],first,path);
      assert.equal(args[1],second,path);
      stable(first);
      stable(second);
    } else {
      if (index === 0) first = self;
      assert.equal(self,first,path);
      stable(first);
    }
    const options = args.at(-1), name = round ? "largestUnit" : "unit";
    check(options,compare ? ["relativeTo"] : [name,"relativeTo"]);
    if (!compare) assert.equal(Object.getOwnPropertyDescriptor(options,name).value,unit,path);
    const actual = Object.getOwnPropertyDescriptor(options,"relativeTo").value;
    const optionGets = [], fieldGets = [];
    let relative = actual;
    if (rows === numbers) assert.equal(actual,rows[index],path);
    else {
      check(actual,Object.keys(rows[index]));
      for (const [key,v] of Object.entries(rows[index]))
        assert.equal(Object.getOwnPropertyDescriptor(actual,key).value,v,path);
      relative = new Proxy(actual,{get(target,k,receiver) {
        fieldGets.push(k);
        return Reflect.get(target,k,receiver);
      }});
    }
    args[args.length-1] = new Proxy(options,{get(target,k,receiver) {
      optionGets.push(k);
      return k === "relativeTo" ? relative : Reflect.get(target,k,receiver);
    }});
    try { Reflect.apply(fn,self,args); }
    catch (e) {
      assert.deepEqual(optionGets,reads,path);
      assert.deepEqual(fieldGets,rows === numbers ? [] : fields,path);
      assert.equal(Object.getPrototypeOf(e),E.prototype,path);
      assert.equal(e.constructor,E,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      caught = e;
      index++;
      throw e;
    }
    assert.fail(path+" accepted invalid relativeTo");
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args[0],E,path);
    assert.ok(!inside && typeof args[1] === "function",path);
    if (rows === numbers) assert.ok(args[2].includes("("+rows[index]+")"),path);
    inside = true;
    const result = Reflect.apply(fn,self,args);
    assert.ok(caught && errors.has(caught),path);
    inside = false;
    caught = undefined;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(index,rows.length,path);
  assert.equal(errors.size,rows.length,path);
  assert.equal(inputs.size,compare ? 2 : 1,path);
  for (const d of inputs.keys()) stable(d);
}
