import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";

const profile = "arraySortDelete";
const path = "test/built-ins/Array/prototype/sort/delete-holes.js";
const spec = {profile,sha256:"c82e0f572cb0aa632af7265e17e1b69adeebab94491a11a976f483d7195d75f3"};
const modes = ["sloppy","strict"];
const includes = ["compareArray.js"];
const helpers = new Map([...scripts,
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);
const {verifyEval,requireSource,trace} = pinned(new Map([[path,spec]]),
  new Map([[profile,{modes,flags:[],includes}]]),helpers);

export function validateArraySortDelete(row, name) {
  assert.deepEqual([row.path,name,row.sha256,row.phase,row.type,row.modes,row.features,
    row.flags,row.includes,row.harness],
    [path,profile,spec.sha256,"positive",null,modes,[],[],includes,[...helpers.keys()]],row.path);
}

const data = t => [t[0],t[1],t[2],t[3]];
const target = [1,2,0,0];
const locked = {value:-1,writable:true,enumerable:false,configurable:false};

function complete(ctx,result) {
  assert.equal(result,undefined,path);
  assert.equal(ctx.testable,true,path);
  assert.equal(ctx.i,2,path);
  assert.deepEqual(Array.from(ctx.ctors),[ctx.Uint8Array,ctx.Uint32Array],path);
  assert.equal(ctx.ctor,ctx.Uint32Array,path);
  assert.equal(ctx.ab.maxByteLength,256,path);
  assert.equal(ctx.ab.byteLength,16,path);
  assert.equal(ctx.ta.buffer,ctx.ab,path);
  assert.deepEqual(data(ctx.ta),target,path);
  assert.ok(Object.isFrozen(ctx.holes),path);
  assert.deepEqual(Reflect.ownKeys(ctx.holes),["length"],path);
  assert.deepEqual(Array.from(ctx.checks),["0","1"],path);
  assert.deepEqual(Array.from(ctx.deletions),["0","1"],path);
  assert.deepEqual(Array.from(ctx.arr),[1,2,-1],path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.arr,2),locked,path);
}

function instrument(ctx) {
  const views = [];
  const traps = [];
  const growth = [];
  let comparisons = 0, writes = 0, method = 0, inside, spy, problem;
  function check(action) {
    try { return action(); }
    catch (e) { problem ??= e; throw e; }
  }
  function watch(base,k,apply) {
    const old = base[k];
    base[k] = new Proxy(old,{apply});
    assert.notEqual(base[k],old,path);
  }
  watch(ctx.ArrayBuffer.prototype,"resize",(resize,self,args)=>{
    const n = args[0];
    check(()=>{
      assert.equal(self,ctx.ab,path);
      assert.equal(args.length,1,path);
      assert.equal(self.byteLength,growth.at(-1) ?? 0,path);
      if (inside) assert.equal(n,inside.width*4,path);
    });
    const out = Reflect.apply(resize,self,args);
    check(()=>{
      assert.equal(out,undefined,path);
      assert.equal(self.byteLength,n,path);
      growth.push(n);
    });
    return out;
  });

  watch(ctx.Object,"defineProperty",(define,self,args)=>{
    const [value,k,d] = args;
    check(()=>{
      if (k === "length" && value === ctx.ta) {
        const width = views.length ? 4 : 1;
        assert.equal(ctx.ctor,views.length ? ctx.Uint32Array : ctx.Uint8Array,path);
        assert.equal(ctx.ctor.BYTES_PER_ELEMENT,width,path);
        assert.equal(value.buffer,ctx.ab,path);
        assert.equal(ctx.ab.byteLength,width*2,path);
        assert.deepEqual(data(value),[2,1,undefined,undefined],path);
        const info = {value,width,reads:0,compares:0};
        views.push(info);
        watch(d,"get",(getter,recv,xs)=>{
          const result = Reflect.apply(getter,recv,xs);
          check(()=>{
            assert.equal(recv,value,path);
            assert.equal(xs.length,0,path);
            assert.equal(result,4,path);
            info.reads++;
          });
          return result;
        });
        watch(d,"set",()=>check(()=>assert.fail("Unexpected length assignment "+path)));
      } else {
        assert.equal(value,ctx.arr,path);
        assert.equal(k,"2",path);
        assert.equal(inside,ctx.arr,path);
        assert.deepEqual([d.value,d.writable,d.configurable],[-1,true,false],path);
        writes++;
      }
    });
    return Reflect.apply(define,self,args);
  });

  ctx.Proxy = new Proxy(ctx.Proxy,{construct(ctor,args,newTarget) {
    const [t,h] = args;
    assert.equal(t,ctx.holes,path);
    assert.ok(Object.isFrozen(t),path);
    for (const name of ["get","has","deleteProperty"]) {
      watch(h,name,(trap,receiver,xs)=>{
        check(()=>{
          assert.equal(receiver,h,path);
          assert.equal(xs[0],t,path);
          assert.equal(xs.length,name === "get" ? 3 : 2,path);
          if (name === "get") assert.equal(xs[2],spy,path);
        });
        const answer = Reflect.apply(trap,receiver,xs);
        traps.push([name,xs[1],answer]);
        return answer;
      });
    }
    spy = Reflect.construct(ctor,args,newTarget);
    return spy;
  }});

  watch(ctx.Array.prototype,"sort",(sort,self,args)=>{
    const i = method++;
    if (i === 2) {
      assert.equal(self,spy,path);
      assert.equal(args.length,0,path);
      const answer = Reflect.apply(sort,self,args);
      assert.equal(answer,spy,path);
      return answer;
    }
    const item = views[i];
    check(()=>{
      assert.equal(args.length,1,path);
      if (i < 2) {
        assert.equal(item.value,self,path);
        assert.equal(item.reads,0,path);
      } else {
        assert.equal(i,3,path);
        assert.equal(ctx.arr,self,path);
        assert.equal(2 in self,false,path);
      }
    });
    const comparator = args[0];
    args[0] = new Proxy(comparator,{apply(compare,receiver,xs) {
      const count = growth.length;
      const prior = writes;
      check(()=>{
        assert.equal(receiver,undefined,path);
        assert.equal(xs.length,2,path);
        assert.ok(xs.every(x=>x === 1 || x === 2),path);
        if (item) {
          assert.equal(item.reads,1,path);
          item.compares++;
        } else comparisons++;
        assert.equal(self[0],2,path);
        assert.equal(self[1],1,path);
        inside = item ?? self;
      });
      const value = Reflect.apply(compare,receiver,xs);
      check(()=>{
        assert.equal(value,xs[0]-xs[1],path);
        if (item) {
          assert.equal(growth.length,count+1,path);
          assert.deepEqual(data(self),[2,1,0,0],path);
        } else {
          assert.equal(writes,prior+1,path);
          assert.deepEqual(Object.getOwnPropertyDescriptor(self,2),locked,path);
        }
        inside = undefined;
      });
      return value;
    }});
    try { Reflect.apply(sort,self,args); }
    catch (e) {
      check(()=>{
        assert.equal(inside,undefined,path);
        assert.equal(e.constructor,ctx.TypeError,path);
        if (item) {
          assert.equal(item.reads,1,path);
          assert.deepEqual(data(self),target,path);
        } else assert.deepEqual(Array.from(self),[1,2,-1],path);
      });
      throw e;
    }
    return check(()=>assert.fail(path));
  });

  return result=>{
    if (problem) throw problem;
    complete(ctx,result);
    assert.equal(method,4,path);
    assert.equal(views.length,2,path);
    assert.deepEqual(views.map(v=>v.reads),[7,7],path);
    assert.ok(views.every(v=>v.compares > 0),path);
    assert.deepEqual(growth,[2,1,2,...Array(views[0].compares).fill(4),
      8,...Array(views[1].compares).fill(16)],path);
    assert.deepEqual(traps,[["get","length",2],["has","0",false],["has","1",false],
      ["deleteProperty","0",true],["deleteProperty","1",true]],path);
    assert.ok(comparisons>0,path);
    assert.equal(writes,comparisons,path);
  };
}

export function observeArraySortDelete({row,source,profile:name},harness) {
  validateArraySortDelete(row,name);
  assert.equal(verifyEval(row,name,harness),false,path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>result=>complete(ctx,result));
    trace(row,mode,spec,source,instrument);
  }
  return row.modes.length;
}
