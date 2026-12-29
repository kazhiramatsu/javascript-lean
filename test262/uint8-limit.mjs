import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/prototype/setFromBase64/trailing-garbage-empty.js",{"sha256":"c7e378a945b612e14ab04299db6bb7cd221ce7669428e94c40858666757d0fa5","kind":"empty","probes":30,"profile":"uint8Limit","calls":15}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/trailing-garbage.js",{"sha256":"a71b45ce1744bcc73f624aee88c8a5ca4b2948cb0dabc71c1286b0ab5bbf219e","kind":"full","probes":87,"profile":"uint8Limit","calls":27}],
]);

const profile = "uint8Limit";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

const modes=["loose","strict","stop-before-partial"];
const data=[0x69,0xa6,0x9a], zeros=[0,0,0];
const product=(n,count,bad)=>Array.from({length:count},(_,i)=>"a".repeat(n+i)+"#")
  .flatMap(s=>modes.map(mode=>({s,mode,bad})));

function capture(ctx,path,spec,instrument) {
  const full=spec.kind==="full";
  const rows=full ? [...product(0,4,true),...product(4,5,false)] : product(0,5,false);
  assert.equal(rows.length,spec.calls,path);
  const initial=full ? zeros : [], changed=full ? data : [];
  const checks=[];
  for (const row of rows) {
    const label='"'+row.s+'"', end=' with lastChunkHandling="'+row.mode+'"';
    if(row.bad) checks.push([ctx.SyntaxError,label+" is rejected"+end,row]);
    else {
      checks.push([full ? 4 : 0,"Read for "+label+end,row]);
      checks.push([full ? 3 : 0,"Write for "+label+end,row]);
      for(const [i,x] of changed.entries()) checks.push([x,"Index="+i+" for "+label+end,row]);
    }
  }
  assert.equal(checks.length,spec.probes,path);

  let checksSeen=0,calls=0,fills=0,active=false,filled=false,buffer,last,raised;
  const reports=new Set(), options=new Set();
  function state(self,bytes) {
    assert.equal(self,ctx.u8,path);
    assert.equal(Object.getPrototypeOf(self),ctx.Uint8Array.prototype,path);
    buffer ??= self.buffer;
    assert.equal(buffer,self.buffer,path);
    assert.equal(buffer.byteLength,initial.length,path);
    assert.equal(self.byteOffset,0,path);
    assert.deepEqual([...self],bytes,path);
  }
  function watch(holder,key,apply) {
    const desc=Object.getOwnPropertyDescriptor(holder,key);
    Object.defineProperty(holder,key,{...desc,value:new Proxy(desc.value,{apply})});
  }
  for(const k of ["throws","sameValue"]) watch(ctx.assert,k,(fn,self,args)=>{
    const [value,message,row]=checks[checksSeen++];
    assert.equal(args.length,3,path);
    assert.equal(args[2],message,path);
    assert.equal(ctx.lastChunkHandling,row.mode,path);
    assert.equal(ctx[full ? row.bad ? "invalid" : "valid" : "string"],row.s,path);
    if (!row.bad) {
      assert.equal(k,"sameValue",path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      if(instrument) {
        assert.equal(row,rows[calls-1],path);
        assert.equal(ctx.result,last,path);
      }
      state(ctx.u8,changed);
      return Reflect.apply(fn,self,args);
    }
    assert.equal(k,"throws",path);
    assert.equal(args[0],ctx.SyntaxError,path);
    if (instrument) assert.equal(row,rows[calls],path);
    state(ctx.u8,initial);
    let errors=0;
    args[1]=new Proxy(args[1],{apply(body,receiver,params){
      assert.equal(active,false,path);
      raised=undefined;
      active=true;
      try { return Reflect.apply(body,receiver,params); }
      catch(e) {
        assert.equal(Object.getPrototypeOf(e),ctx.SyntaxError.prototype,path);
        if (instrument) assert.equal(e,raised,path);
        errors++;
        throw e;
      } finally { active=false; }
    }});
    const answer=Reflect.apply(fn,self,args);
    assert.equal(errors,1,path);
    state(ctx.u8,initial);
    return answer;
  });
  if (instrument) {
    if (full) watch(Object.getPrototypeOf(ctx.Uint8Array.prototype),"fill",(fn,self,args)=>{
      assert.equal(filled,false,path);
      assert.equal(rows[calls].bad,false,path);
      assert.deepEqual([...args],[0],path);
      state(self,fills===0 ? initial : changed);
      assert.equal(Reflect.apply(fn,self,args),self,path);
      fills++;
      filled=true;
      state(self,initial);
      return self;
    });
    watch(ctx.Uint8Array.prototype,"setFromBase64",(fn,self,args)=>{
      const row=rows[calls++];
      state(self,initial);
      assert.equal(row.bad,active,path);
      assert.equal(filled,full && !row.bad,path);
      filled=false;
      assert.equal(args.length,2,path);
      assert.equal(args[0],row.s,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual({...args[1]},{lastChunkHandling:row.mode},path);
      assert.ok(!options.has(args[1]),path);
      options.add(args[1]);
      try { last=Reflect.apply(fn,self,args); }
      catch(e) {
        if (!row.bad) throw e;
        state(self,initial);
        assert.equal(e.constructor,ctx.SyntaxError,path);
        raised=e;
        throw e;
      }
      assert.equal(row.bad,false,path);
      assert.equal(Object.getPrototypeOf(last),ctx.Object.prototype,path);
      assert.ok(!reports.has(last),path);
      reports.add(last);
      assert.deepEqual(Reflect.ownKeys(last),["read","written"],path);
      for (const [name,value] of [["read",full ? 4 : 0],["written",full ? 3 : 0]]) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(last,name),
          {value,configurable:true,writable:true,enumerable:true},path);
      }
      state(self,changed);
      return last;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    state(ctx.u8,changed);
    assert.equal(checksSeen,spec.probes,path);
    if (instrument) {
      assert.equal(calls,spec.calls,path);
      assert.equal(fills,full ? 15 : 0,path);
      assert.equal(filled,false,path);
      assert.equal(reports.size,15,path);
    }
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uint8Limit = makeObserver(cases,monitor);
