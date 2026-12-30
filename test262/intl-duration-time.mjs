import assert from "node:assert/strict";
import {Script} from "node:vm";
import {durationRow,observeDurationBounds} from "./intl-duration-bounds.mjs";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
    ["test/intl402/DurationFormat/prototype/format/duration-out-of-range-2.js","41f582f1ff97db7b5b3985b07108d298ab52efa382a5488d8358d199bcc6ea5f"]
]);
export const intlDurationTimeSite=path=>files.has(path);
export function intlDurationTimeMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationTime",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// Reuse the same Float64 and BigUint64 pair observation for mixed durations.
// The call list is computed independently by exact integer arithmetic.
export function observePredecessors(undo,ctx,path,expected) {
  const seen=new Set(), records=[];
  let pending;
  hookNumberUnit(undo,ctx,"Float64Array",{
    construct(fn,args,target) {
      assert.equal(target,ctx.Float64Array,path);
      assert.equal(pending,undefined,path);
      assert.equal(args.length,1,path);
      assert.ok(records.length<expected.length,path);
      const [input]=expected[records.length];
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(args[0]),[input],path);
      const floats=Reflect.construct(fn,args,target);
      assert.equal(floats[0],input,path);
      assert.equal(floats.length,1,path);
      assert.equal(floats.byteOffset,0,path);
      assert.equal(floats.buffer.byteLength,8,path);
      assert.ok(!seen.has(floats.buffer),path);
      seen.add(floats.buffer);
      pending=floats;
      return floats;
    }
  },path);
  hookNumberUnit(undo,ctx,"BigUint64Array",{
    construct(fn,args,target) {
      assert.equal(target,ctx.BigUint64Array,path);
      assert.ok(pending,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],pending.buffer,path);
      const words=Reflect.construct(fn,args,target);
      assert.equal(words.buffer,pending.buffer,path);
      assert.equal(words.length,1,path);
      assert.equal(words.byteOffset,0,path);
      records.push({words,bits:words[0],floats:pending});
      pending=undefined;
      return words;
    }
  },path);
  return ()=>{
    assert.equal(pending,undefined,path);
    assert.equal(records.length,expected.length,path);
    for(const [i,{words,bits,floats}] of records.entries()) {
      assert.equal(words[0],bits-1n,path);
      assert.equal(floats[0],expected[i][1],path);
    }
    return records.length;
  };
}

const N=9007199254740992n;
const names=["days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const scales=[1000n,1000000n,1000000000n];
const lowerBy=[1024n,1048576n,1073741824n];
const previous=scales.map((x,i)=>[Number(N*x),Number(N*x-lowerBy[i])]);
function rows(good) {
  const fields=[86400n,3600n,60n,1n].map(d=>[Number((N-1n)/d+(good?0n:1n))]);
  for(const [i,x] of scales.entries()) fields.push([Number((good?N-1n:N)*x),previous[i][+good]]);
  return fields;
}
const entries=[rows(false),rows(true)];
const calls=entries.flatMap((table,g)=>table.flatMap((xs,i)=>xs.flatMap(x=>
  [durationRow(names[i],x,!!g),durationRow(names[i],-x,!!g)])));

export function traceIntlDurationTime(ctx,script,path) {
  assert.ok(files.has(path),path);
  const undo=[], tables=[], unique=new Set();
  const finish=observeDurationBounds(ctx,path,calls);
  const views=observePredecessors(undo,ctx,path,previous);
  hookNumberUnit(undo,ctx.Object,"entries",{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),names,path);
      const out=Reflect.apply(fn,self,args), at=tables.length;
      assert.ok(at<entries.length,path);
      assert.equal(Object.getPrototypeOf(out),ctx.Array.prototype,path);
      assert.equal(out.length,7,path);
      for(const [i,pair] of out.entries()) {
        assert.equal(Object.getPrototypeOf(pair),ctx.Array.prototype,path);
        assert.equal(pair.length,2,path);
        assert.equal(pair[0],names[i],path);
        assert.equal(pair[1],args[0][names[i]],path);
        assert.equal(Object.getPrototypeOf(pair[1]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(pair[1]),entries[at][i],path);
        for(const a of [pair,pair[1]]) {
          assert.ok(!unique.has(a),path);
          unique.add(a);
        }
      }
      tables.push(args[0]);
      return out;
    }
  },path);
  try {
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    const [df,rejected,accepted]=new Script("[df,invalidValues,validValues]").runInContext(ctx,{timeout:1000});
    assert.equal(tables.length,2,path);
    assert.equal(tables[0],rejected,path);
    assert.equal(tables[1],accepted,path);
    assert.equal(views(),3,path);
    assert.equal(finish(df),40,path);
    return 40;
  } finally {
    for(const restore of undo) restore();
  }
}
