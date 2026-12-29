import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Array/prototype/pop/clamps-to-integer-limit.js", {digest:"7115df0d0ecea2e4d7eba9ede1b8fcf22e1d85487678c61e74ae1f4d88323ab4",method:"pop",kind:"clamp",list:false}],
  ["test/built-ins/Array/prototype/pop/length-near-integer-limit.js", {digest:"ec3854460f7a72a29e70efbb519ac0e21a7596f515df2324a005e6bc3cf67eab",method:"pop",kind:"last",list:false}],
  ["test/built-ins/Array/prototype/push/clamps-to-integer-limit.js", {digest:"5beec801c694eca8622a064483174e1477d288488eaefbceae2534b4f11c445e",method:"push",kind:"clamp",list:false}],
  ["test/built-ins/Array/prototype/push/length-near-integer-limit.js", {digest:"186e5a411922854b563c53563c5b0d5314a5a38a58524ffae595e6fd50fd2324",method:"push",kind:"last",list:false}],
  ["test/built-ins/Array/prototype/push/throws-if-integer-limit-exceeded.js", {digest:"8d5d53df4e44a635bf5b9c04f818135ca270a06ce405ceb67216f8768545f5ce",method:"push",kind:"blocked",list:false}],
  ["test/built-ins/Array/prototype/splice/clamps-length-to-integer-limit.js", {digest:"67a63c8e1949311cadf14faf050db229da8f0976b8dbe0b853edd4b48ef9a9c4",method:"splice",kind:"clamp",list:false}],
  ["test/built-ins/Array/prototype/splice/throws-if-integer-limit-exceeded.js", {digest:"977c92b178a6af83678dcc6d16807e51e99953e65b2423805af88701724b2114",method:"splice",kind:"blocked",list:false}],
  ["test/built-ins/Array/prototype/unshift/clamps-to-integer-limit.js", {digest:"70ce2fa0a12ec9607ab4cf6718f38970f962318d4e155316f57509fa7e060ce9",method:"unshift",kind:"clamp",list:false}],
  ["test/built-ins/Array/prototype/unshift/throws-if-integer-limit-exceeded.js", {digest:"28283b53d3a3a0ce0e7764d5c8bb804d7856d5fb7ce44254e90f1611396cdd53",method:"unshift",kind:"blocked",list:false}],
  ["test/built-ins/Array/prototype/slice/length-exceeding-integer-limit-proxied-array.js", {digest:"475e0b135b8a218fff681ab62bfd29d02d22629ff7c53f3e915fc5f30d6ab950",method:"slice",kind:"proxy",list:true}],
  ["test/built-ins/Array/prototype/slice/length-exceeding-integer-limit.js", {digest:"92cdd37f32b339c53c9a827aa656a3fc233957ca8e8f52ba7e0432b4454778c6",method:"slice",kind:"slice",list:true}],
  ["test/built-ins/Array/prototype/splice/length-and-deleteCount-exceeding-integer-limit.js", {digest:"2696b40845ddc900d76d2eea47c7f44401fc252826d8674a3c57ab756a735146",method:"splice",kind:"remove",list:true}],
  ["test/built-ins/Array/prototype/splice/length-exceeding-integer-limit-shrink-array.js", {digest:"441386470d2365d364c8ab3c7915985940985a7091b9cd42fbc12c4c89fc4a9f",method:"splice",kind:"shrink",list:true}],
  ["test/built-ins/Array/prototype/splice/length-near-integer-limit-grow-array.js", {digest:"5be580f92663b895b944b8c095ad706e23701209ddd1983cbd5b68317c01ef7f",method:"splice",kind:"grow",list:true}],
  ["test/built-ins/Array/prototype/toSpliced/length-clamped-to-2pow53minus1.js", {digest:"551fb2ec45a075966cc787eb3b349fd5afea782068cbf512b2a31814746a59fb",method:"toSpliced",kind:"skip",list:true}],
]);
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);
export const arrayHighPaths = Array.from(cases.keys());
export function arrayHighProfile(path) {
  const info = cases.get(path);
  if (info) return info.list ? "arrayHighList" : "arrayHigh";
}
export function validateArrayHigh(row,profile) {
  const {path} = row;
  assert.ok(cases.has(path),path);
  assert.equal(profile,arrayHighProfile(path),path);
  const {digest,kind,list} = cases.get(path);
  assert.equal(row.sha256,digest,path);
  const features = kind === "skip" ? ["change-array-by-copy","exponentiation"] : ["exponentiation"];
  const includes = list ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,includes,["assert.js","sta.js",...includes]],path);
}

const cap = 9007199254740991;
const high = 9007199254740994;
const item = "new-value";
const key = offset => String(cap-offset);
const fields = (...offsets) => offsets.map(o => [key(o),key(o)]);
const get = n => ["get",key(n)];
const del = n => ["delete",key(n)];
const write = (n,v) => ["set",key(n),v];
const resize = n => ["set","length",n];
const read = n => [["has",key(n)],get(n)];
const hole = n => ["has",key(n)];

function plan({method,kind}) {
  const test = (length,before,args,answer,effects,after,n,same=[],throws=false) =>
    ({length,before,args,answer,events:[["get","length"],...effects],after,n,same,throws});
  if (kind === "clamp" || kind === "blocked") {
    const pop = method === "pop";
    const n = pop ? cap-1 : cap;
    return [cap,cap+1,high,Infinity].map(x => kind === "blocked" ?
      test(x,[],method === "splice" ? [0,0,null] : [null],undefined,[],[],x,[],true) :
      test(x,[],[],pop ? undefined : method === "splice" ? [] : cap,
        pop ? [get(1),del(1),resize(n)] : [resize(n)],[],n,[n]));
  }
  if (kind === "last") {
    return [method === "pop" ?
      test(cap,fields(2,1,0),[],key(1),[get(1),del(1),resize(cap-1)],fields(2,0),cap-1,
        [key(1),cap-1,key(2),false,key(0)]) :
      test(cap-1,fields(2,0),[item],cap,[write(1,item),resize(cap)],
        [...fields(2,0),[key(1),item]],cap,[cap,key(2),item,key(0)])];
  }
  if (kind === "proxy" || kind === "slice") {
    const rows = fields(3,2,1,0);
    const args = [[cap-2],[cap-2,cap-1],[cap-2,9007199254740996],[-2],[-2,-1]];
    return args.map((a,i) => {
      const short = i === 1 || i === 4;
      const reads = kind === "proxy" ? [["get","constructor"]] : [];
      return test(high,rows,a,short ? [key(2)] : [key(2),key(1)],
        [...reads,...read(2),...short ? [] : read(1)],rows,high);
    });
  }
  if (kind === "remove") {
    return [test(high,fields(3,2,1,0),[cap-2,9007199254740996],[key(2),key(1)],
      [...read(2),...read(1),del(1),del(2),resize(cap-2)],fields(3,0),cap-2,
      [cap-2,key(3),false,false,key(0)])];
  }
  if (kind === "shrink") {
    return [test(high,fields(5,4,3,1,0),[cap-4,1],[key(4)],
      [...read(4),...read(3),write(4,key(3)),hole(2),del(3),...read(1),write(2,key(1)),
       del(1),resize(cap-1)],[...fields(5,0),[key(4),key(3)],[key(2),key(1)]],cap-1,
      [cap-1,key(5),key(3),false,key(1),false,key(0)])];
  }
  if (kind === "grow") {
    return [test(cap-1,fields(6,5,4,2,0),[cap-5,0,item],[],
      [...read(2),write(1,key(2)),hole(3),del(2),...read(4),write(3,key(4)),
       ...read(5),write(4,key(5)),write(5,item),resize(cap)],
      [...fields(6,0),[key(5),item],[key(4),key(5)],[key(3),key(4)],[key(1),key(2)]],cap,
      [cap,key(6),item,key(5),key(4),false,key(2),key(0)])];
  }
  assert.equal(kind,"skip");
  const ns = [cap-2,cap-1,cap,cap+1,high].map(n=>[String(n),n]);
  return [test(9007199254741012,ns,[0,cap-2],[cap-2,cap-1],[get(2),get(1)],ns,9007199254741012,[2])];
}

function observe(ctx,path,info) {
  const {method,kind,list} = info;
  const receiver = kind === "proxy" ? "proxy" : "arrayLike";
  const schedule = plan(info);
  const errors = new Set();
  const arrays = new Set();
  let index = 0, same = 0, checks = 0;
  let asserting = false, observed;
  const eq = (x,y) => assert.equal(x,y,path);
  const test = () => schedule[index-1];
  function state(obj,length,rows) {
    eq(obj.length,length);
    const own = kind === "proxy" ? ctx.array : obj;
    const names = Object.getOwnPropertyNames(own).filter(k=>k !== "length").sort();
    assert.deepEqual(names,rows.map(([k])=>k).sort(),path);
    if (kind === "proxy") eq(own.length,0);
    for (const [k,v] of rows) {
      const d = Object.getOwnPropertyDescriptor(own,k);
      eq(d.value,v);
      eq(d.writable && d.enumerable && d.configurable,true);
    }
  }
  function complete() {
    if (!index) return;
    eq(same,test().same.length);
    eq(checks,list ? 1 : 0);
  }

  ctx.Array.prototype[method] = new Proxy(ctx.Array.prototype[method],{apply(fn,self,args) {
    if (self !== ctx[receiver]) return Reflect.apply(fn,self,args);
    complete();
    same = checks = 0;
    const step = schedule[index++];
    assert.ok(step,path);
    eq(asserting,step.throws);
    assert.deepEqual(Array.from(args),step.args,path);
    state(self,step.length,step.before);
    const events = [];
    const monitor = new Proxy(self,{
      get(t,k) { events.push(["get",k]); return Reflect.get(t,k,t); },
      has(t,k) { events.push(["has",k]); return Reflect.has(t,k); },
      set(t,k,v) { events.push(["set",k,v]); return Reflect.set(t,k,v,t); },
      deleteProperty(t,k) { events.push(["delete",k]); return Reflect.deleteProperty(t,k); },
    });
    let value, raised;
    try { value = Reflect.apply(fn,monitor,args); }
    catch (e) { raised = e; }
    assert.deepEqual(events,step.events,path);
    state(self,step.n,step.after);
    if (step.throws) {
      eq(raised?.constructor,ctx.TypeError);
      eq(Object.getPrototypeOf(raised),ctx.TypeError.prototype);
      assert.ok(!errors.has(raised),path);
      errors.add(raised);
      throw raised;
    }
    eq(raised,undefined);
    if (Array.isArray(step.answer)) {
      eq(Object.getPrototypeOf(value),ctx.Array.prototype);
      eq(Array.isArray(value),true);
      assert.ok(!arrays.has(value),path);
      arrays.add(value);
      assert.deepEqual(Array.from(value),step.answer,path);
    } else eq(value,step.answer);
    observed = value;
    return value;
  }});

  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    eq(asserting,false);
    eq(args[0],ctx.TypeError);
    const before = index;
    asserting = true;
    const result = Reflect.apply(fn,self,args);
    eq(index,before+1);
    asserting = false;
    return result;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    const want = test().same[same++];
    eq(args[0],want);
    eq(args[1],want);
    return Reflect.apply(fn,self,args);
  }});
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{apply(fn,self,args) {
    eq(list,true);
    eq(checks++,0);
    eq(args[0],observed);
    assert.deepEqual(Array.from(args[1]),test().answer,path);
    return Reflect.apply(fn,self,args);
  }});
  return completion => {
    eq(completion,undefined);
    complete();
    eq(asserting,false);
    eq(index,schedule.length);
    eq(errors.size,schedule.filter(s=>s.throws).length);
    eq(arrays.size,schedule.filter(s=>Array.isArray(s.answer)).length);
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeArrayHigh({row,source,profile},harness) {
  validateArrayHigh(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const info = cases.get(row.path);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const program = new Script(raw,{filename:row.path});
    const run = ctx => program.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    const ctx = fresh(row,harness);
    assert.equal(new Script("2 ** 53").runInContext(ctx,{timeout:1000}),cap+1,row.path);
    const check = observe(ctx,row.path,info);
    check(run(ctx));
  }
  return row.modes.length;
}
