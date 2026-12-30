import assert from "node:assert/strict";
import {intlEach,intlRoster} from "./intl-each.mjs";

const files=new Map([
  ["test/intl402/Collator/this-value-ignored.js","2aeae73102a4d3ef3dea09fd35420268ecbf98088970d006e85802c69738ccdd"],
  ["test/intl402/DateTimeFormat/this-value-ignored.js","dcf644ae48aa9ea71c8f1b0a1400c4c7144fc4b6e2a081f877ba058d22eb782e"],
  ["test/intl402/NumberFormat/this-value-ignored.js","b1d153b0bd4b0002f86d372361e40bd8869ce80001130c608482abf980a09709"]
]);
export const intlIgnoredSite=path=>files.has(path);
export function intlIgnoredMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlIgnored",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],
      ["sloppy","strict"]],path);
}

export function traceIntlIgnored(ctx,script,path) {
  assert.ok(files.has(path),path);
  const active=path.split("/")[2], undo=[], seen=new Set();
  let source, first, second, made, limit, completed, total=0, phase="idle";
  function hook(obj,key,hooks) {
    const d=Object.getOwnPropertyDescriptor(obj,key);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(obj,key,d));
  }
  function brand(value,ctor) {
    assert.equal(Object.getPrototypeOf(value),ctor.prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),[],path);
    assert.ok(!seen.has(value),path);
    seen.add(value);
    return value;
  }
  function entered(name,useNew,fn,args,invoke) {
    assert.equal(phase,"first",path);
    assert.equal(name,source,path);
    assert.ok(completed<limit,path);
    assert.equal(useNew,completed===0,path);
    made=useNew;
    assert.equal(args.length,0,path);
    first=brand(invoke(),fn);
    phase="call";
    return first;
  }
  try {
    for(const name of intlRoster) {
      const ctor=ctx.Intl[name];
      assert.equal(ctor.call,ctx.Function.prototype.call,path);
      hook(ctx.Intl,name,{
        construct(fn,args,target) {
          assert.equal(target,ctx.Intl[name],path);
          return entered(name,true,fn,args,()=>Reflect.construct(fn,args,target));
        },
        apply(fn,self,args) {
          if(phase==="first") {
            assert.equal(self,undefined,path);
            return entered(name,false,fn,args,()=>Reflect.apply(fn,self,args));
          }
          assert.equal(phase,"call",path);
          assert.equal(name,active,path);
          assert.equal(args.length,0,path);
          assert.equal(self,first,path);
          if(active!=="Collator") assert.equal(self instanceof fn,false,path);
          second=brand(Reflect.apply(fn,self,args),fn);
          assert.deepEqual(Reflect.ownKeys(first),[],path);
          phase="check";
          return second;
        }
      });
    }
    hook(ctx.assert,"notSameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"check",path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],first,path);
        assert.equal(args[1],second,path);
        const style=made?'"new"':"constructor as function";
        assert.equal(args[2],active+" object created with "+style+" was not ignored as this-value.",path);
        assert.notEqual(first,second,path);
        const result=Reflect.apply(fn,self,args);
        completed++;
        total++;
        phase="first";
        return result;
      }
    });
    intlEach(ctx,script,path,(name,index)=>{
      assert.equal(phase,"idle",path);
      source=name;
      limit=active!=="Collator" && name===active?0:index<3?2:1;
      completed=0;
      phase="first";
      return ()=>{
        assert.equal(phase,"first",path);
        assert.equal(completed,limit,path);
        phase="idle";
      };
    });
    assert.equal(total,active==="Collator"?9:7,path);
    assert.equal(seen.size,total*2,path);
    return total;
  } finally {
    for(const restore of undo) restore();
  }
}
