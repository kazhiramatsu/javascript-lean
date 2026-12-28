import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/typedarray-backed-by-resizable-buffer-grow-before-end.js",{"sha256":"70007e8355b26d75532e8c6178c125435deaabdc5b1d7f972f63e14914ddf5e5","kind":"growLast","probesPerCtor":24}],
  ["test/language/statements/for-of/typedarray-backed-by-resizable-buffer-grow-mid-iteration.js",{"sha256":"1c14104d68a07fdd0b781126370fef1fba4cf77b232cd7710dba5a8c57c6d6ad","kind":"growMid","probesPerCtor":48}],
  ["test/language/statements/for-of/typedarray-backed-by-resizable-buffer-shrink-mid-iteration.js",{"sha256":"9ea4ec1695892ea57dc550acf61bd0941edbcb683d6adb9533467be1a0c8accb","kind":"shrink","probesPerCtor":81}],
  ["test/language/statements/for-of/typedarray-backed-by-resizable-buffer-shrink-to-zero-mid-iteration.js",{"sha256":"1db997b1f8eb56faf5160e8e3f1d9490ae537a5df0cbe2a4f345d70c2ab812ba","kind":"zero","probesPerCtor":45}],
  ["test/language/statements/for-of/typedarray-backed-by-resizable-buffer.js",{"sha256":"557c9a06af557659e1a712a9e220941654dd675b5c100322bfb3c697b720b557","kind":"fixed","probesPerCtor":17}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfResize,
};

const digests = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
  ["resizableArrayBufferUtils.js","029aa552050861eb85fe9d848a52716dfd24747dcaf06f2a8937cb510ab31f50"],
]);

// Call before enabling string compilation for this one realm, after
// forOfMetadata and the source digest check in forOfPlan have passed.
export function verifyResizeHarness(row,harness) {
  assert.ok(cases.has(row.path),row.path);
  return verifyResizeHelpers(row,harness);
}

export function verifyResizeHelpers(row,harness,compareArray=true) {
  const names = [...digests.keys()].filter(name => compareArray || name !== "compareArray.js");
  assert.deepEqual(row.harness,names,row.path);
  for (const name of names) {
    const expected = digests.get(name);
    assert.equal(createHash("sha256").update(harness.get(name)).digest("hex"),expected,name);
  }
  return true;
}

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

export function constructors(ctx,path) {
  const roster = Array.from(inspect(ctx,"ctors"));
  const names = ["Uint8Array","Int8Array","Uint16Array","Int16Array","Uint32Array",
    "Int32Array","Float32Array","Float64Array","Uint8ClampedArray"];
  if (inspect(ctx,"typeof Float16Array !== 'undefined'")) names.push("Float16Array");
  names.push("BigUint64Array","BigInt64Array","MyUint8Array","MyFloat32Array","MyBigInt64Array");
  assert.equal(roster.length,names.length,path);
  assert.equal(new Set(roster).size,names.length,path);
  for (const [i,name] of names.entries()) {
    const C = roster[i];
    assert.equal(typeof C,"function",path);
    assert.equal(C.name,name,path);
    assert.equal(C,inspect(ctx,name),path);
    if (name.startsWith("My")) {
      const base = inspect(ctx,name.slice(2));
      assert.equal(Object.getPrototypeOf(C),base,path);
      assert.equal(Object.getPrototypeOf(C.prototype),base.prototype,path);
    }
    const bits = name.match(/[0-9]+/)[0];
    assert.equal(C.BYTES_PER_ELEMENT,Number(bits)/8,path);
  }
  return roster;
}

const integers = (lo,hi) => Array.from({ length:hi-lo },(_,i) => i+lo);

// Every expected branch is fixed independently of the implementation
// under observation. "null" denotes the pending TypeError branch.
function views(kind,C) {
  const w = C.BYTES_PER_ELEMENT;
  const task = (offset,length,values,after,bytes) =>
    ({ C,w,offset,length,values,after,bytes });
  const grow = (offset,after) =>
    task(offset,10-offset,[...integers(offset,10),...Array(10).fill(0)],after,20*w);
  switch (kind) {
    case "growLast": return [grow(0,10),grow(2,8)];
    case "growMid": return [
      task(0,3,[0,1,2],2,20*w),task(2,3,[2,3,4],2,20*w),grow(0,2),grow(2,2)];
    case "shrink": return [
      task(0,3,[0,1,2],2,5*w),task(0,3,null,2,1),
      task(2,3,[2,3,4],2,5*w),task(2,3,null,2,0),
      task(0,10,[0,1,2,3,4],2,5*w),task(2,8,null,2,w),task(2,8,[2,3],2,2*w)];
    case "zero": return [
      task(0,3,null,2,0),task(2,3,null,2,0),task(0,10,[0,1],2,0),task(2,8,null,2,0)];
    case "fixed": return [
      task(0,3,[0,1,2]),task(0,0,[]),task(2,3,[2,3,4]),task(2,0,[]),
      task(0,10,integers(0,10)),task(2,8,integers(2,10)),task(10,0,[])];
    default: return assert.fail(kind);
  }
}

function schedule(roster,kind) {
  const steps = [];
  for (const C of roster) {
    for (const [i,task] of views(kind,C).entries()) {
      const push = (name,index) => steps.push({name,task,index});
      if (kind !== "fixed" || i === 0) {
        push("allocate");
        for (let j=0;j<10;j++) {
          push("convert",j);
          push("same",j);
        }
      }
      if (!task.values) push("throws");
      if (kind !== "fixed") push("probe");
      if (task.values) {
        push("compare");
        if (kind !== "fixed") push("hit");
      }
    }
  }
  return steps;
}

function monitorForOfResize(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const roster = constructors(ctx,path);
  const steps = schedule(roster,spec.kind);
  const expected = spec.probesPerCtor * roster.length;
  const error = inspect(ctx,"TypeError");
  const prototype = inspect(ctx,"ArrayBuffer.prototype");
  const allocated = new Set();
  let cursor = 0;
  let probes = 0;
  let current;
  function next(name) {
    const step = steps[cursor++];
    assert.equal(step?.name,name,path);
    return step;
  }
  function watch(receiver,key,invoke) {
    receiver[key] = new Proxy(receiver[key],{apply(fn,self,args) {
      return invoke(args,() => Reflect.apply(fn,self,args));
    }});
  }
  function checkBuffer({C,w},bytes) {
    assert.equal(Object.getPrototypeOf(current),prototype,path);
    assert.equal(current.resizable,true,path);
    assert.equal(current.maxByteLength,20*w,path);
    assert.equal(current.byteLength,bytes,path);
    const n = Math.floor(bytes/w);
    const actual = Array.from(new C(current,0,n),Number);
    assert.deepEqual(actual,integers(0,n).map(i => i < 10 ? i : 0),path);
  }
  watch(ctx,"CreateResizableArrayBuffer",(args,run) => {
    const {task:{w}} = next("allocate");
    assert.deepEqual([...args],[10*w,20*w],path);
    current = run();
    assert.ok(!allocated.has(current),path);
    allocated.add(current);
    return current;
  });
  watch(ctx,"MayNeedBigInt",(args,run) => {
    const {task:{C},index} = next("convert");
    const [view,n] = args;
    assert.equal(args.length,2,path);
    assert.equal(Object.getPrototypeOf(view),C.prototype,path);
    assert.equal(view.buffer,current,path);
    assert.deepEqual([view.byteOffset,view.length,n],[0,10,index],path);
    const result = run();
    assert.equal(result,C.name.includes("Big") ? BigInt(index) : index,path);
    return result;
  });
  watch(ctx,"TestIterationAndResize",(args,run) => {
    const {task} = next("probe");
    const {C,w,offset,length,values,after,bytes} = task;
    const [view,output,buffer,trigger,size] = args;
    assert.equal(args.length,5,path);
    assert.equal(Object.getPrototypeOf(view),C.prototype,path);
    assert.equal(view.buffer,current,path);
    assert.equal(buffer,current,path);
    assert.deepEqual([view.byteOffset,view.length,trigger,size],[offset*w,length,after,bytes],path);
    if (values) assert.deepEqual(Array.from(output),values,path);
    else assert.equal(output,null,path);
    checkBuffer(task,10*w);
    let result;
    try {
      result = run();
    } catch (err) {
      assert.equal(values,null,path);
      assert.equal(err.constructor,error,path);
      checkBuffer(task,bytes);
      throw err;
    }
    assert.ok(values,path);
    assert.equal(result,undefined,path);
    checkBuffer(task,bytes);
    return result;
  });
  for (const [key,event] of [["sameValue","same"],["compareArray","compare"],["throws","throws"]]) {
    watch(ctx.assert,key,(args,run) => {
      const {task} = next(event);
      if (key === "sameValue") {
        assert.deepEqual([...args],["number","number"],path);
      } else if (key === "throws") {
        assert.equal(args.length,2,path);
        assert.equal(args[0],error,path);
        assert.equal(typeof args[1],"function",path);
      } else {
        const [actual,wanted,...message] = args;
        assert.ok(Array.isArray(actual) && Array.isArray(wanted),path);
        assert.deepEqual(Array.from(actual),task.values,path);
        assert.deepEqual(Array.from(wanted),task.values,path);
        assert.deepEqual(message,spec.kind === "fixed" ? [] :
          ["TestIterationAndResize: list of iterated values"],path);
        if (spec.kind === "fixed") checkBuffer(task,10*task.w);
      }
      const result = run();
      assert.equal(result,undefined,path);
      probes++;
      return result;
    });
  }
  watch(ctx,"assert",(args,run) => {
    next("hit");
    assert.deepEqual([...args],[true,"TestIterationAndResize: resize condition should have been hit"],path);
    const result = run();
    assert.equal(result,undefined,path);
    probes++;
    return result;
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(cursor,steps.length,path);
    assert.equal(probes,expected,path);
    assert.equal(allocated.size,roster.length * (spec.kind === "fixed" ? 1 : views(spec.kind,roster[0]).length),path);
  };
}
