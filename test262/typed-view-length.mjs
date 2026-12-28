import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const selector = /^test\/built-ins\/TypedArray\/prototype\/(byteOffset|byteLength|length)\/(BigInt\/)?resizable-array-buffer-(auto|fixed)\.js$/;
export const viewLengthProfile = path => selector.test(path) ? "typedViewLength" : undefined;

export function viewLengthMetadata(row,profile = "typedViewLength") {
  assert.equal(profile,"typedViewLength",row.path);
  assert.equal(viewLengthProfile(row.path),profile,row.path);
  const big = !!selector.exec(row.path)[2];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],
      [...(big ? ["ArrayBuffer","BigInt"] : []),"TypedArray","resizable-arraybuffer"],
      ["testTypedArray.js"],[...helpers.keys()]],row.path);
}

// Schedule sampling affects only these extra engine observations. The
// theorem quantifies over every allocation outcome for every constructor.
export function viewSchedules(fixed,mode = "all") {
  assert.ok(mode === "all" || mode === "representative");
  const size = fixed ? 3 : 5;
  const full = (1 << size) - 1, alternating = full & 0x55;
  const masks = mode === "all" ? Array.from({length:full+1},(_,i)=>i) :
    [0,full,alternating,full ^ alternating];
  return masks.map(mask => Array.from({length:size},(_,i) => !!(mask & (1 << i))));
}

export function viewLengthPlan(row,source,harness,mode = "all") {
  viewLengthMetadata(row);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const schedules = viewSchedules(selector.exec(row.path)[3] === "fixed",mode);
  return (fresh,script,completion) => {
    for (const schedule of schedules) {
      const ctx = fresh();
      const finish = observeView(ctx,row.path,schedule);
      assert.equal(script.runInContext(ctx,{timeout:1000}),completion,row.path);
      finish();
    }
  };
}

function checkView(path,field,fixed,schedule,buffers,{ctor,events}) {
  const w = ctor.BYTES_PER_ELEMENT;
  const sizes = [5*w,3*w,3*w-1,...(fixed ? [] : [w,0])];
  assert.equal(events.length,sizes.length*2+1,path);
  const {array,buffer} = events[0];
  assert.equal(Object.getPrototypeOf(array),ctor.prototype,path);
  assert.ok(buffer.resizable && !buffers.has(buffer),path);
  buffers.add(buffer);
  let bytes = 4*w;
  for (let i=0; i<=sizes.length; i++) {
    const get = events[2*i];
    const valid = bytes >= (fixed ? 3 : 1)*w;
    const length = valid ? fixed ? 2 : Math.floor((bytes-w)/w) : 0;
    const value = field === "byteOffset" ? (valid ? w : 0) :
      field === "byteLength" ? length*w : length;
    assert.equal(get.array,array,path);
    assert.equal(get.buffer,buffer,path);
    assert.deepEqual([get.args,get.bytes,get.value],[[],bytes,value],path);
    if (i === sizes.length) break;
    const resize = events[2*i+1];
    assert.equal(resize.buffer,buffer,path);
    assert.deepEqual([resize.args,resize.before,resize.max,resize.ok],
      [[sizes[i]],bytes,w*5,schedule[i]],path);
    if (schedule[i]) bytes = sizes[i];
    assert.equal(resize.after,bytes,path);
  }
  assert.equal(buffer.byteLength,bytes,path);
}

export function observeView(ctx,path,schedule) {
  const [,field,group,geometry] = selector.exec(path);
  const fixed = geometry === "fixed";
  assert.equal(schedule.length,fixed ? 3 : 5,path);
  assert.ok(schedule.every(x => typeof x === "boolean"));
  const roster = factoryRoster(ctx,!!group,true);
  const key = group ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const views = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const desc = Object.getOwnPropertyDescriptor(views,field);
  const ab = ctx.ArrayBuffer.prototype;
  const seen = [], outside = [];
  let calls = 0, active;
  Object.defineProperty(views,field,{...desc,get:new Proxy(desc.get,{
    apply(fn,array,args) {
      const value = Reflect.apply(fn,array,args);
      const buffer = array.buffer;
      (active?.events ?? outside).push({array,buffer,args:[...args],value,bytes:buffer.byteLength});
      return value;
    }
  })});
  // No assertions inside the source's catch region. A native refusal
  // on a requested success leaves ok unset and fails the later check.
  ab.resize = new Proxy(ab.resize,{
    apply(fn,buffer,args) {
      const event = {buffer,args:[...args],before:buffer.byteLength,max:buffer.maxByteLength};
      (active?.events ?? outside).push(event);
      if (!active || !schedule[active.index++]) {
        event.ok = false;
        event.after = buffer.byteLength;
        throw new ctx.RangeError("resize allocation failed");
      }
      const value = Reflect.apply(fn,buffer,args);
      event.ok = true;
      event.after = buffer.byteLength;
      return value;
    }
  });
  ctx[key] = new Proxy(ctx[key],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      const visit = new Proxy(args[0],{
        apply(callback,that,pair) {
          const expected = roster[seen.length];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],expected.ctor,path);
          assert.equal(pair[1].name,expected.name,path);
          active = {ctor:pair[0],events:[],index:0};
          seen.push(active);
          const value = Reflect.apply(callback,that,pair);
          active = undefined;
          return value;
        }
      });
      return Reflect.apply(fn,self,[visit,...args.slice(1)]);
    }
  });
  return () => {
    assert.deepEqual([calls,seen.length,outside.length],[1,roster.length,0],path);
    const buffers = new Set();
    for (const run of seen) checkView(path,field,fixed,schedule,buffers,run);
  };
}
