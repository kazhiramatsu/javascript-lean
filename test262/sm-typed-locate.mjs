import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { receiverFailures, trapLength } from "./sm-typed-includes.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/indexOf-and-lastIndexOf.js",{"sha256":"3bb1e3598e2b1dfe4d195b0283582aec42cf5492d76c1dff1339ab5dbb4b752b","kind":"indexAndLast","probes":1454,"profile":"smTypedLocate"}],
]);

const floating = [7,8,9,17,18,19];
const ascending = [1,2,3,4,5];
const repeated = [1,2,1,2,1];
const zeros = [NaN,0,-0];
const narrow = [.1,.2,.3];
const extras = [10,20,10];

function casesFor(last,isFloat) {
  const z=last?2:isFloat?1:0;
  return [
    [ascending,[0],-1], [ascending,[1],0], [ascending,[5],4], [ascending,[6],-1],
    [repeated,[1],last?4:0],
    [zeros,[NaN],-1], [zeros,[0],z], [zeros,[-0],z],
    [ascending,[1,1],last?0:-1], [ascending,[1,-100],last?-1:0],
    [ascending,[3,100],last?2:-1], [ascending,[5,-1],4],
    [repeated,[1,2],2], [repeated,[1,-2],last?2:4],
    [[0,1,2,3,5],[1],1],
    ...(last?[[extras,[10],2],[extras,[10,undefined],0]]:[]),
  ];
}

function special(width) {
  if(width===8) return [[narrow,[.2],1]];
  const name=width===2?"f16round":"fround";
  return [[narrow,[.2],-1],[narrow,[Math[name](.2)],1,name]];
}

export const smTypedLocate=makeObserver(cases,(ctx,{path},mode,spec)=>{
  const { native,all,prototype }=shell(ctx,path);
  const length=Object.getOwnPropertyDescriptor(prototype,"length").get;
  const backing=Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const hostile=trapLength(ctx,path);
  const seen=new Set(),buffers=new Set();
  let pass=0, row=0, cursor=0, rejected=0, filtered=false, header=false;
  let conditions=0, predicates=0, filters=0, rounded=0, checks=0, searches=0;
  let pending, prepared, rounding, widthSeen=false;
  const id=()=>filtered?floating[row]:row;
  const name=()=>pass===0?"indexOf":"lastIndexOf";
  function current(){
    assert.ok(pass<2,path);
    const i=id();
    assert.ok(i>=0&&i<20,path);
    assert.equal(ctx.constructor,filtered?all[19]:all[i],path);
    return all[i];
  }
  function inspect(v,xs){
    const c=current();
    const expected=new native[id()%10](xs);
    assert.equal(Object.getPrototypeOf(v),c.prototype,path);
    assert.equal(Reflect.apply(length,v,[]),expected.length,path);
    const block=Reflect.apply(backing,v,[]);
    assert.equal(Object.getPrototypeOf(block),id()>=10?ctx.SharedArrayBuffer.prototype:ctx.ArrayBuffer.prototype,path);
    assert.equal(block.byteLength,c.BYTES_PER_ELEMENT*xs.length,path);
    if(id()>=10) assert.equal(block,prepared,path);
    else assert.equal(prepared,undefined,path);
    prepared=undefined;
    assert.ok(!seen.has(v)&&!buffers.has(block),path);
    seen.add(v);buffers.add(block);
    for(let i=0;i<xs.length;i++) assert.equal(v[i],expected[i],path);
  }
  const failures=receiverFailures(ctx,path,{toString:name},length,
    v=>{
      assert.ok(!filtered&&header,path);
      assert.equal(cursor,14,path);
      assert.equal(rejected,0,path);
      assert.equal(pending,undefined,path);
      inspect(v,[]);
    },
    i=>{
      assert.equal(cursor,14,path);
      assert.equal(rejected++,i,path);
      checks++;
    });
  const member=ctx.isFloatConstructor;
  ctx.isFloatConstructor=new Proxy(member,{apply(fn,self,args){
    assert.ok(!filtered,path);
    if(args.length===1){
      assert.equal(cursor,5,path);
      assert.equal(args[0],current(),path);
      assert.equal(conditions++,pass*20+row,path);
    }else{
      assert.equal(args.length,3,path);
      assert.equal(row,20,path);
      const j=predicates++-pass*20;
      assert.equal(args[0],all[j],path);
      assert.equal(args[1],j,path);
      assert.equal(args[2],all,path);
    }
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,floating.includes(all.indexOf(args[0])),path);
    return out;
  }});
  const arrays=ctx.Array.prototype;
  arrays.filter=new Proxy(arrays.filter,{apply(fn,self,args){
    if(self!==all) return Reflect.apply(fn,self,args);
    assert.equal(row,20,path);
    assert.equal(filters++,pass,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],ctx.isFloatConstructor,path);
    const out=Reflect.apply(fn,self,args);
    assert.equal(predicates,(pass+1)*20,path);
    assert.equal(Object.getPrototypeOf(out),arrays,path);
    assert.equal(out.length,6,path);
    for(let j=0;j<6;j++) assert.equal(out[j],all[floating[j]],path);
    filtered=true;row=0;
    return out;
  }});
  for(const key of ["f16round","fround"]){
    ctx.Math[key]=new Proxy(ctx.Math[key],{apply(fn,self,args){
      assert.equal(self,ctx.Math,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],.2,path);
      assert.ok(filtered&&cursor===1,path);
      assert.equal(rounding,undefined,path);
      assert.equal(key,current().BYTES_PER_ELEMENT===2?"f16round":"fround",path);
      const v=Reflect.apply(fn,self,args);
      assert.equal(v,Math[key](.2),path);
      assert.notEqual(v,.2,path);
      rounded++;
      rounding=key;
      return v;
    }});
  }
  const plan=()=>filtered?special(current().BYTES_PER_ELEMENT):casesFor(pass===1,floating.includes(id()));
  for(const key of ["indexOf","lastIndexOf"]){
    assert.equal(prototype[key].length,1,path);
    prototype[key]=new Proxy(prototype[key],{apply(fn,self,args){
      assert.equal(key,name(),path);
      assert.equal(pending,undefined,path);
      assert.ok(header||filtered,path);
      if(failures.active()) return failures.invoke(fn,self,args);
      const [xs,expected,answer,narrowed]=plan()[cursor];
      assert.equal(narrowed,rounding,path);
      rounding=undefined;
      if(filtered){
        assert.equal(widthSeen,current().BYTES_PER_ELEMENT===8,path);
      }else{
        assert.equal(rejected,cursor>=14?10:0,path);
      }
      if(cursor===14) hostile.check(self);
      else assert.equal(Object.hasOwn(self,"length"),false,path);
      inspect(self,xs);
      assert.equal(args.length,expected.length,path);
      for(let i=0;i<expected.length;i++) assert.equal(args[i],expected[i],path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,answer,path);
      if(cursor===14) hostile.check(self);
      pending={answer};
      searches++;
      return out;
    }});
  }
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args){
    const c=current();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    if(pending){
      assert.equal(args[0],pending.answer,path);
      pending=undefined;
      if(++cursor===plan().length){
        row++;
        header=widthSeen=false;
        cursor=rejected=0;
        if(filtered&&row===6){filtered=false;pass++;row=0;}
      }
    }else if(!filtered&&!header){
      assert.equal(args[0],1,path);
      header=true;
    }else if(filtered&&c.BYTES_PER_ELEMENT===8&&!widthSeen){
      assert.equal(args[0],8,path);
      widthSeen=true;
    }else{
      assert.ok(id()>=10,path);
      assert.equal(prepared,undefined,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.SharedArrayBuffer.prototype,path);
      prepared=args[0];
    }
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    checks++;
    return out;
  }});
  return out=>{
    assert.equal(out,undefined,path);
    assert.equal(pass,2,path);
    assert.equal(conditions,40,path);
    assert.equal(predicates,40,path);
    assert.equal(filters,2,path);
    assert.equal(rounded,8,path);
    assert.equal(searches,660,path);
    assert.equal(pending,undefined,path);
    assert.equal(prepared,undefined,path);
    assert.equal(rounding,undefined,path);
    assert.equal(seen.size,700,path);
    assert.equal(buffers.size,700,path);
    assert.equal(checks,spec.probes,path);
    failures.finish(400);
    hostile.finish(40);
  };
});
