import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const profile = "arrayJoinNumbers";
const file = "test/built-ins/Array/prototype/join/number-elements.js";
const digest = "54fb044158acf917728c1d413135845a3f0df244ed30bf3bbd2f027cb779fa0b";
const spec = {profile,sha256:digest};
const cases = new Map([[file,spec]]);
const modes = ["sloppy","strict"];
const profiles = new Map([[profile,{modes,flags:[],includes:[]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);

export function validateArrayJoinNumbers(row, name) {
  assert.deepEqual([row.path,name,row.sha256,row.phase,row.type,row.modes,row.features,
    row.flags,row.includes,row.harness],
    [file,profile,digest,"positive",null,modes,[],[],[],["assert.js","sta.js"]],row.path);
}

const plans = [
  { length: 1, args: [], label: "single element: " },
  { length: 2, args: [], label: "default separator: " },
  { length: 2, args: [""], label: "empty separator: " },
  { length: 2, args: ["—"], label: "non-Latin-1 separator: " }
];
const count = 73;

function verifyTable(ctx) {
  assert.equal(ctx.i,count,file);
  assert.equal(ctx.cases.length,count,file);
  assert.equal(ctx.value,-Infinity,file);
  assert.equal(ctx.expected,"-Infinity",file);
  const rows = Array.from(ctx.cases);
  assert.equal(new Set(rows).size,count,file);
  for (const cells of rows) {
    assert.equal(Object.getPrototypeOf(cells),ctx.Array.prototype,file);
    assert.equal(cells.length,2,file);
    const [x,text] = cells;
    assert.equal(typeof x,"number",file);
    assert.equal(typeof text,"string",file);
    assert.equal(ctx.String(x),text,file);
    assert.equal(ctx.Number(text),x === 0 ? 0 : x,file);
  }
}

function observe(ctx, monitored) {
  let joined = 0, checked = 0;
  const fresh = new Set();
  const prototype = ctx.Array.prototype;
  if (monitored) {
    prototype.join = new Proxy(prototype.join,{apply(fn,self,args) {
      assert.equal(joined,checked,file);
      const i = Math.floor(joined / plans.length);
      const {length,args:params} = plans[joined % plans.length];
      assert.ok(i < count,file);
      assert.equal(ctx.i,i,file);
      const [n,text] = ctx.cases[i];
      assert.equal(ctx.value,n,file);
      assert.equal(ctx.expected,text,file);
      assert.ok(Array.isArray(self),file);
      assert.equal(Object.getPrototypeOf(self),prototype,file);
      assert.ok(!fresh.has(self),file);
      fresh.add(self);
      const elements = Array(length).fill(n);
      assert.deepEqual(Array.from(self),elements,file);
      assert.deepEqual(Array.from(args),params,file);
      const actual = Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(self),elements,file);
      assert.equal(actual,length === 1 ? text : text + (params[0] ?? ",") + text,file);
      joined++;
      return actual;
    }});
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
      assert.equal(joined,checked+1,file);
      const i = Math.floor(checked/plans.length);
      const {length,args:params,label} = plans[checked % plans.length];
      assert.equal(ctx.i,i,file);
      assert.equal(self,ctx.assert,file);
      const text = ctx.cases[i][1];
      const answer = length === 1 ? text : text + (params[0] ?? ",") + text;
      assert.deepEqual(Array.from(args),[answer,answer,label+text],file);
      const result = Reflect.apply(fn,self,args);
      checked++;
      return result;
    }});
  }
  return result=>{
    assert.equal(result,undefined,file);
    verifyTable(ctx);
    if (monitored) {
      assert.equal(joined,plans.length*count,file);
      assert.equal(checked,joined,file);
      assert.equal(fresh.size,joined,file);
    }
  };
}

export function observeArrayJoinNumbers({row,profile:name,source},harness) {
  validateArrayJoinNumbers(row,name);
  assert.equal(verifyEval(row,name,harness),false,row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>observe(ctx,false));
    trace(row,mode,spec,source,ctx=>observe(ctx,true));
  }
  return row.modes.length;
}
