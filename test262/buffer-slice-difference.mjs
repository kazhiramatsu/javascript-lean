import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";

export const emptySharedPath = "test/built-ins/SharedArrayBuffer/prototype/slice/zero-length-buffer.js";
export const emptySharedMessage = "SharedArrayBuffer subclass returned this from species constructor";
const digest = "cfbb8c1766ee7b87a53e5b9d072d540d591d874fe7d5e614409519f3169c4dbc";

export function validateEmptyShared(row,profile) {
  assert.equal(profile,"bufferSlice",row.path);
  assert.equal(row.path,emptySharedPath);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["SharedArrayBuffer"],[],[...scripts.keys()]],row.path);
}

function realm(harness) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const [name,hash] of scripts) {
    const source=harness.get(name);
    assert.equal(typeof source,"string",name);
    assert.equal(sha256(source),hash,name);
    new Script(source,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function failure(ctx,script) {
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (err) {
    assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,emptySharedPath);
    assert.equal(err.constructor,ctx.TypeError,emptySharedPath);
    assert.equal(err.message,emptySharedMessage,emptySharedPath);
    return err;
  }
  assert.fail("Recheck empty SharedArrayBuffer slicing on the pinned runtime");
}

// The first realm runs the intact script. A separate realm verifies the
// failing invocation, its receiver, and the identity of the propagated
// exception. In particular no length assertion has run when it throws.
export function observeEmptyShared({row,source,profile},harness) {
  validateEmptyShared(row,profile);
  const path=row.path;
  assert.equal(sha256(source),digest,path);
  for (const mode of row.modes) {
    const prefix=mode==="strict"?'"use strict";\n':"";
    const script=new Script(prefix+source,{filename:path});
    failure(realm(harness),script);
    const ctx=realm(harness);
    const proto=ctx.SharedArrayBuffer.prototype;
    const events=[];
    proto.slice=new Proxy(proto.slice,{
      apply(fn,self,args) {
        const event={self,args};
        events.push(event);
        try { return Reflect.apply(fn,self,args); }
        catch (err) { event.error=err; throw err; }
      },
    });
    const err=failure(ctx,script);
    assert.equal(events.length,1,path);
    const [event]=events;
    assert.equal(event.error,err,path);
    assert.equal(event.args.length,0,path);
    assert.equal(Object.getPrototypeOf(event.self),proto,path);
    assert.equal(event.self.byteLength,0,path);
    assert.equal(new Script("sharedArrayBuffer").runInContext(ctx,{timeout:1000}),event.self,path);
    assert.equal(ctx.result,undefined,path);
    // Independent controls distinguish the empty shared receiver from
    // plain empty buffers and from a nonempty shared receiver.
    const control=realm(harness);
    for (const [ctor,length] of [[control.ArrayBuffer,0],[control.SharedArrayBuffer,1]]) {
      const buffer=new ctor(length);
      const copy=buffer.slice();
      assert.notEqual(buffer,copy,path);
      assert.equal(copy.byteLength,length,path);
      assert.equal(Object.getPrototypeOf(copy),ctor.prototype,path);
    }
  }
  return row.modes.length;
}
