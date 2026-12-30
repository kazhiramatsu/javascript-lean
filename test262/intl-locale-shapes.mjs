import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/DateTimeFormat/constructor-default-value.js","77cdeb926fcef3879e81be700cad9f929b6428c9589a2d7a58d7627ae0e56baf"],
  ["test/intl402/NumberFormat/constructor-default-value.js","d59b1567af2db8d1452e2655c64fcf8ae5fa5d55b7f0090d16f299c43ea36f95"],
  ["test/intl402/NumberFormat/constructor-locales-arraylike.js","75ff24453a97401ff788d3676e7643c4c5be45c7d35770695343466bad394887"],
  ["test/intl402/NumberFormat/constructor-locales-string.js","671085e1c819cf9255ec286564527902e88808de093e20d5524337b9b0037471"],
  ["test/intl402/NumberFormat/constructor-locales-toobject.js","45d10d380488bd01ae9ee9b8c004376085781b29026901c488abed4a5086a59b"]
]);
const fields = {
  DateTimeFormat:["locale","calendar","day","month","year","numberingSystem","timeZone"],
  NumberFormat:["locale","minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
    "numberingSystem","style","useGrouping"],
};
export const intlLocaleShapesSite = path => files.has(path);
export function intlLocaleShapesMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlLocaleShapes",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function projected(ctx,path,obj,keys) {
  assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
  return keys.map(k=>{
    const d=Object.getOwnPropertyDescriptor(obj,k);
    if(d===undefined) {
      assert.equal(Reflect.has(obj,k),false,path+": "+k);
      return undefined;
    }
    assert.ok(Object.hasOwn(d,"value") && d.writable && d.enumerable && d.configurable,path+": "+k);
    return d.value;
  });
}

export function preflightIntlLocaleShapes(ctx,path) {
  assert.ok(files.has(path),path);
  const service=path.split("/")[2],C=ctx.Intl[service];
  assert.equal(typeof C,"function",path);
  for (const proto of [ctx.Object,ctx.Boolean,ctx.Number,ctx.Symbol]) {
    assert.equal(Reflect.has(proto.prototype,"length"),false,path);
  }
  const explicit=path.endsWith("-arraylike.js") || path.endsWith("-string.js");
  const read=()=>projected(ctx,path,new C(explicit?["en-US"]:[]).resolvedOptions(),fields[service]);
  assert.deepEqual(read(),read(),path);
}

export function traceIntlLocaleShapes(ctx,script,path) {
  preflightIntlLocaleShapes(ctx,path);
  const service=path.split("/")[2],C=ctx.Intl[service],keys=fields[service];
  const wrappers=path.endsWith("-toobject.js"), omitted=path.endsWith("-default-value.js");
  const useNew=wrappers || omitted, pairs=wrappers?4:1;
  const undo=[],inputs=[],instances=[],records=[],rows=[];
  let inline=0, errors=0, reads=0;
  function patch(o,k,hooks) {
    const d=Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(o,k,d));
  }
  function box(i,v) {
    if (i===8) return assert.equal(v,null,path);
    const idx=i>>1;
    if (idx===2) {
      assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(v),[],path);
      if (i%2) assert.notEqual(v,inputs.at(-1),path);
      return;
    }
    let raw=v;
    if (i%2) {
      const ctor=[ctx.Boolean,ctx.Number,null,ctx.Symbol][idx];
      assert.equal(Object.getPrototypeOf(v),ctor.prototype,path);
      assert.deepEqual(Reflect.ownKeys(v),[],path);
      raw=Reflect.apply(ctor.prototype.valueOf,v,[]);
      if (idx===3) assert.notEqual(raw,inputs.at(-1),path);
    }
    if (idx===3) {
      assert.equal(typeof raw,"symbol",path);
      assert.equal(raw.description,undefined,path);
    } else assert.equal(raw,[true,42][idx],path);
  }
  function input(i,args) {
    const v=args[0];
    assert.equal(args.length,omitted?i*2:1,path);
    if (wrappers) return box(i,v);
    if (i===1) {
      assert.equal(Object.getPrototypeOf(v),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(v),omitted?[]:["en-US"],path);
      assert.deepEqual(Reflect.ownKeys(v),omitted?["length"]:["0","length"],path);
      if (omitted) {
        assert.equal(Object.getPrototypeOf(args[1]),null,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),[],path);
      }
    } else if (!omitted) {
      if (path.endsWith("-arraylike.js")) {
        assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(v),["0","length"],path);
        assert.equal(v.length,1,path);
        assert.equal(v[0],"en-US",path);
      } else assert.equal(v,"en-US",path);
    }
  }
  function enter(args,invoke) {
    const i=inputs.length;
    assert.ok(i<2*pairs+Number(wrappers),path);
    assert.equal(i,rows.length,path);
    assert.equal(inline,Math.floor(i/2)*keys.length,path);
    input(i,args);
    inputs.push(args[0]);
    let out;
    try { out=invoke(); }
    catch (e) {
      assert.ok(wrappers && i===8,path);
      assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
      assert.equal(e.name,"TypeError",path);
      errors++;
      throw e;
    }
    assert.equal(Object.getPrototypeOf(out),C.prototype,path);
    assert.ok(!instances.includes(out),path);
    instances.push(out);
    return out;
  }
  try {
    patch(ctx.Intl,service,{
      construct(fn,args,target) {
        assert.equal(useNew,true,path);
        assert.equal(target,ctx.Intl[service],path);
        return enter(args,()=>Reflect.construct(fn,args,target));
      },
      apply(fn,self,args) {
        assert.equal(useNew,false,path);
        assert.equal(self,ctx.Intl,path);
        return enter(args,()=>Reflect.apply(fn,self,args));
      }
    });
    patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        assert.equal(self,instances.at(-1),path);
        assert.equal(rows.length+1,inputs.length,path);
        const obj=Reflect.apply(fn,self,args);
        assert.ok(!records.includes(obj),path);
        records.push(obj);
        const index=rows.length, row=projected(ctx,path,obj,keys);
        if(index%2) assert.deepEqual(row,rows.at(-1),path);
        rows.push(row);
        return new Proxy(obj,{get(o,key,r) {
          assert.equal(index,2*Math.floor(inline/keys.length)+reads%2,path);
          assert.equal(key,keys[inline%keys.length],path);
          assert.equal(reads>>1,inline,path);
          reads++;
          const value=Reflect.get(o,key,r);
          assert.equal(value,row[inline%keys.length],path);
          return value;
        }});
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        const col=inline%keys.length,group=Math.floor(inline/keys.length);
        assert.equal(rows.length,2*(group+1),path);
        assert.equal(reads,2*(inline+1),path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],rows[2*group][col],path);
        assert.equal(args[1],rows[2*group+1][col],path);
        inline++;
        return Reflect.apply(fn,self,args);
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2100}),undefined,path);
    assert.equal(errors,Number(wrappers),path);
    assert.equal(inline,pairs*keys.length,path);
    assert.equal(reads,inline*2,path);
    assert.equal(rows.length,2*pairs,path);
    assert.equal(inputs.length,2*pairs+Number(wrappers),path);
    return inputs.length;
  } finally {
    for(const restore of undo) restore();
  }
}
