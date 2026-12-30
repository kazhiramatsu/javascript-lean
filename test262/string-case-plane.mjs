import assert from "node:assert/strict";

export const casePlanePath = "test/staging/sm/String/string-upper-lower-mapping.js";
export function casePlaneMetadata(row,profile) {
  assert.equal(profile,"stringCasePlane",row.path);
  assert.equal(row.path,casePlanePath);
  assert.equal(row.sha256,"9a4ddd91a0916bb7b02d96ae8368bf51047b835b8eb04a192f3714b598945ede",row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

const size = 0x10000;

// Run the unmodified source and harness first. In an isolated second
// realm, count conversions and match the operands of every comparison.
export function observeCasePlane(row,script,ctx,trace) {
  const {path} = row;
  assert.equal(process.versions.unicode,"17.0",path);
  assert.equal(script.runInContext(ctx,{timeout:10000}),undefined,path);
  assert.equal(ctx.i,size,path);
  assert.equal(ctx.mapping.length,size,path);
  let calls = 0, upper = 0, lower = 0, compared = 0;
  const str = trace.String, proto = str.prototype, check = trace.assert;
  str.fromCharCode = new Proxy(str.fromCharCode,{apply(fn,self,args) {
    assert.equal(self,str,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],calls,path);
    assert.equal(compared,1+2*calls,path);
    ++calls;
    return Reflect.apply(fn,self,args);
  }});
  for (const [key,slot] of [["toUpperCase",0],["toLowerCase",1]]) {
    proto[key] = new Proxy(proto[key],{apply(fn,self,args) {
      const i = slot ? lower++ : upper++;
      assert.equal(calls,i+1,path);
      assert.equal(compared,1+2*i+slot,path);
      assert.equal(args.length,0,path);
      assert.equal(self,String.fromCharCode(i),path);
      return Reflect.apply(fn,self,args);
    }});
  }
  check.sameValue = new Proxy(check.sameValue,{apply(fn,self,args) {
    assert.equal(self,check,path);
    assert.equal(args.length,2,path);
    const index = compared++;
    if (!index) {
      assert.equal(args[0],size,path);
      assert.equal(args[1],size,path);
    } else {
      const pos = index-1;
      assert.equal(args[1],trace.mapping[pos>>1][pos&1],path);
    }
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(trace,{timeout:15000}),undefined,path);
  assert.deepEqual([trace.i,calls,upper,lower,compared],[size,size,size,size,1+2*size],path);
}
