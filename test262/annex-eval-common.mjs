import assert from "node:assert/strict";

export function expectData(path,obj,key,value,writable,enumerable,configurable) {
  const d = Object.getOwnPropertyDescriptor(obj,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.writable,writable,path);
  assert.equal(d.enumerable,enumerable,path);
  assert.equal(d.configurable,configurable,path);
  assert.equal(d.value,value,path);
}

// The original assertions make all required function calls. Inspect their
// descriptors without executing a second user invocation.
export function ordinary(path,f,functionProto,objectProto) {
  assert.equal(typeof f,"function",path);
  assert.equal(Object.getPrototypeOf(f),functionProto,path);
  expectData(path,f,"name","f",false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}

export function alternate(path,ctx,expected) {
  assert.equal("_f" in ctx,expected,path);
  if (expected) expectData(path,ctx,"_f",undefined,true,true,true);
}
