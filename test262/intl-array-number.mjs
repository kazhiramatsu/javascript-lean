import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {factoryRoster} from "./typed-callback.mjs";
const files=new Map([
  ["test/intl402/Array/prototype/toLocaleString/calls-toLocaleString-number-elements.js","299086b70d84b3e6d4efb1b64ef5df4b8572559957d06f38b283b7e988271028"],
  ["test/intl402/TypedArray/prototype/toLocaleString/calls-toLocaleString-number-elements.js","e0e2f26f988fce4e7096ae48a825e311e83b3927dd170d5a69fef9d9e4d4e297"]
]);

export const intlArrayNumberSite=path=>files.has(path);
export function intlArrayNumberMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  const typed=path.includes("/TypedArray/");
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,typed?"intlArrayNumberTyped":"intlArrayNumber",path);
  const includes=typed?["testTypedArray.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],typed?["TypedArray"]:[],includes,["assert.js","sta.js",...includes],
      ["sloppy","strict"]],path);
}

export function traceIntlArrayNumber(ctx,script,path) {
  assert.ok(files.has(path),path);
  const typed=path.includes("/TypedArray/");
  const roster=typed?factoryRoster(ctx,false):[];
  const parent=typed?Object.getPrototypeOf(ctx.Int8Array.prototype):ctx.Array.prototype;
  const undo=[],seen=new Set();
  let stable, nested, previous, visits=0, calls=0, direct=0, ctor;
  let phase=typed?"direct":"ready";
  function checkArgs(args) {
    assert.equal(args.length,2,path);
    assert.equal(args[0],"th-u-nu-thai",path);
    assert.equal(args[0],ctx.locale,path);
    assert.equal(args[1],ctx.options,path);
    assert.equal(Object.getPrototypeOf(ctx.options),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(ctx.options),["minimumFractionDigits"],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.options,"minimumFractionDigits"),
      {value:3,writable:true,enumerable:true,configurable:true},path);
  }
  try {
    if(typed) hookNumberUnit(undo,ctx,"testWithTypedArrayConstructors",{
      apply(fn,self,args) {
        assert.equal(phase,"helper",path);
        assert.equal(ctx.expected,stable,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0].length,1,path);
        phase="waiting";
        const callback=new Proxy(args[0],{
          apply(f,that,values) {
            assert.equal(phase,"waiting",path);
            assert.equal(values.length,2,path);
            assert.ok(visits<roster.length,path);
            assert.equal(values[0],roster[visits].ctor,path);
            assert.equal(values[1].name,roster[visits].name,path);
            ctor=values[0];
            phase="ready";
            const out=Reflect.apply(f,that,values);
            assert.equal(out,undefined,path);
            assert.equal(phase,"checked",path);
            visits++;
            phase="waiting";
            return out;
          }
        });
        const out=Reflect.apply(fn,self,[callback]);
        assert.equal(phase,"waiting",path);
        assert.equal(visits,roster.length,path);
        phase="complete";
        return out;
      }
    },path);
    hookNumberUnit(undo,parent,"toLocaleString",{
      apply(fn,self,args) {
        assert.equal(phase,"ready",path);
        checkArgs(args);
        assert.ok(!seen.has(self),path);
        seen.add(self);
        assert.equal(Object.getPrototypeOf(self),typed?ctor.prototype:ctx.Array.prototype,path);
        assert.equal(self.length,1,path);
        assert.equal(self[0],0,path);
        assert.equal(Object.hasOwn(self,0),true,path);
        assert.equal(typed,ctx.ArrayBuffer.isView(self),path);
        assert.equal(!typed,ctx.Array.isArray(self),path);
        if(typed) assert.equal(self.byteLength,ctor.BYTES_PER_ELEMENT,path);
        phase="inside";
        const out=Reflect.apply(fn,self,args);
        assert.equal(phase,"called",path);
        assert.equal(out,nested,path);
        previous=out;
        phase=typed?"assert":"direct";
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.Number.prototype,"toLocaleString",{
      apply(fn,self,args) {
        const scalar=phase==="direct";
        assert.ok(scalar||phase==="inside",path);
        assert.equal(self,0,path);
        assert.equal(ctx.n,0,path);
        checkArgs(args);
        const out=Reflect.apply(fn,self,args);
        assert.equal(typeof out,"string",path);
        if(scalar) {
          assert.equal(direct++,0,path);
          stable=out;
          phase=typed?"helper":"assert";
        } else {
          nested=out;
          calls++;
          phase="called";
        }
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],previous,path);
        assert.equal(args[1],stable,path);
        assert.equal(previous,stable,path);
        const out=Reflect.apply(fn,self,args);
        phase=typed?"checked":"complete";
        return out;
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(phase,"complete",path);
    assert.equal(direct,1,path);
    assert.equal(calls,typed?roster.length:1,path);
    assert.ok(calls>0,path);
    return calls;
  } finally {
    for(const restore of undo) restore();
  }
}
