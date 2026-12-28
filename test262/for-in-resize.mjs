// ECMA-262 edition 16, 14.7.5.9. A TypedArray is exempt from the
// ordinary for-in order rule. These observations do not grant coverage.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const resizeOrderProfile = "forInResize";
const path = "test/language/statements/for-in/resizable-buffer.js";
const digest = "f3cb58eba8a5ccbc6036d95359d317cace7986f72e7ced811d5068e2596bb810";

const digests = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["resizableArrayBufferUtils.js","029aa552050861eb85fe9d848a52716dfd24747dcaf06f2a8937cb510ab31f50"],
]);

export function validateResizeOrder(row,profile) {
  assert.equal(profile,resizeOrderProfile);
  assert.equal(row.path,path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,[],["sloppy","strict"]],path);
  assert.deepEqual(row.includes,["resizableArrayBufferUtils.js"],path);
  assert.deepEqual(row.harness,[...digests.keys()],path);
}

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function constructors(ctx,path) {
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

function checkBuffer(rab) {
  assert.equal(rab.byteLength,100,path);
  assert.equal(rab.maxByteLength,200,path);
  assert.equal(rab.resizable,true,path);
}

function inspectOrders(ctx,roster) {
  const ctors = inspect(ctx,"ctors");
  let visits = 0, checks = 0, buffer;
  for (const [i,C] of roster.entries()) {
    ctors[i] = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(newTarget,ctors[i],path);
        assert.equal(visits,i,path);
        assert.equal(checks,i,path);
        assert.equal(args.length,3,path);
        const [rab,offset,length] = args;
        if (i === 0) buffer = rab;
        assert.equal(rab,buffer,path);
        checkBuffer(rab);
        assert.equal(offset,0,path);
        assert.equal(length,3,path);
        const view = Reflect.construct(target,args,target);
        assert.equal(view.buffer,rab,path);
        assert.equal(view.byteOffset,0,path);
        assert.equal(view.byteLength,3*C.BYTES_PER_ELEMENT,path);
        assert.equal(view.length,3,path);
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        assert.deepEqual(Reflect.ownKeys(view),["0","1","2"],path);
        for (const key of ["0","1","2"]) {
          assert.equal(Object.getOwnPropertyDescriptor(view,key).enumerable,true,path);
        }
        visits++;
        return view;
      }
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(visits,checks+1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"012",path);
      assert.equal(args[1],"012",path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      checks++;
      return result;
    }
  });
  return () => {
    assert.equal(visits,roster.length,path);
    assert.equal(checks,visits,path);
    assert.equal(buffer,inspect(ctx,"rab"),path);
    checkBuffer(buffer);
  };
}

export function observeResizeOrder(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,1,path);
  const [{ source,row,profile }] = selection;
  validateResizeOrder(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const [name,expected] of digests) {
    assert.equal(sha256(harness.get(name)),expected,name);
  }
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{ filename:path });
    for (const inspectViews of [false,true]) {
      // Only this digest-checked harness constructs its three empty
      // subclasses dynamically. Keep pristine and inspected runs apart.
      const ctx = scriptContext({ codeGeneration:{ strings:true,wasm:false } });
      for (const filename of row.harness) {
        new Script(harness.get(filename),{ filename }).runInContext(ctx,{ timeout:1000 });
      }
      const roster = constructors(ctx,path);
      const end = inspectViews ? inspectOrders(ctx,roster) : null;
      assert.equal(script.runInContext(ctx,{ timeout:1000 }),undefined,path);
      checkBuffer(inspect(ctx,"rab"));
      end?.();
    }
  }
  return row.modes.length;
}
