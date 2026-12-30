import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/DateTimeFormat/constructor-options-toobject.js",{service:"DateTimeFormat",
    sha256:"eaaabc923ff3ca664a3b023aa31edcb7374195e6cc313b07586a251d8fd05b93",features:[],inherited:false
  }],
  ["test/intl402/NumberFormat/constructor-options-toobject.js",{service:"NumberFormat",
    sha256:"033f9254291f8d045a0769deb5231059389e1dc255d6fe05bb57df9eb060a2f9",features:[],inherited:false
  }],
  ["test/intl402/RelativeTimeFormat/constructor/constructor/options-toobject-prototype.js",{service:"RelativeTimeFormat",
    sha256:"12402508d20e8a518aadb606bab0f0ec24e448743b61c4c6d992e823f3121bb2",features:["Intl.RelativeTimeFormat"],inherited:true
  }],
  ["test/intl402/RelativeTimeFormat/constructor/constructor/options-toobject.js",{service:"RelativeTimeFormat",
    sha256:"4dd08910a018149e49abf2d4767e5d628dbd22a2dc29890cc47270653f71b04a",features:["Intl.RelativeTimeFormat"],inherited:false
  }],
]);

const fields={
  DateTimeFormat:["locale","calendar","day","month","year","numberingSystem","timeZone"],
  NumberFormat:["locale","minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
    "numberingSystem","style","useGrouping"],
  RelativeTimeFormat:["style","numeric"]
};

export const optionBoxSite = path => files.has(path);
export const pairStability = path => plan(path).service !== "RelativeTimeFormat";

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export function intlOptionBoxMetadata(row,profile) {
  const {path}=row,p=plan(path);
  assert.equal(profile,"intlOptionBox",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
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

export function preflightIntlOptionBox(ctx,path) {
  const {service}=plan(path),C=ctx.Intl[service],keys=fields[service];
  assert.equal(typeof C,"function",path);
  for(const ctor of [ctx.Object,ctx.Boolean,ctx.String,ctx.Number,ctx.Symbol])
    for(const key of keys) assert.equal(Reflect.has(ctor.prototype,key),false,path+": "+key);
  if(service==="RelativeTimeFormat") return 4;
  const read=()=>projected(ctx,path,new C(["en-US"],{}).resolvedOptions(),keys);
  assert.deepEqual(read(),read(),path);
  return 11;
}

// Check the native primitive, original wrappers and two distinct
// Symbol() allocations before observing the corresponding own fields.
export function traceIntlOptionBox(ctx,script,path) {
  const {service,inherited}=plan(path);
  const C=ctx.Intl[service],keys=fields[service],pair=service!=="RelativeTimeFormat";
  const calls=[],instances=[],rows=[],undo=[];
  const expected=inherited?["short","auto"]:["long","always"];
  let inline=0,errors=0;
  function patch(o,k,hooks) {
    const d=Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(o,k,d));
  }
  function ordinary(o) {
    assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(o),[],path);
  }
  function input(i,v) {
    if(!pair) {
      for(let j=0;j<keys.length;j++) {
        const prop=Object.getOwnPropertyDescriptor(ctx.Object.prototype,keys[j]);
        if(!inherited) assert.equal(prop,undefined,path);
        else assert.deepEqual(prop,{value:expected[j],writable:false,enumerable:false,configurable:false},path);
      }
      if(i===3) {
        assert.equal(typeof v,"symbol",path);
        assert.equal(v.description,undefined,path);
      } else assert.equal(v,[true,"test",7][i],path);
      return;
    }
    if(i===10) return assert.equal(v,null,path);
    const idx=i>>1;
    if(idx===3) {
      ordinary(v);
      if(i%2) assert.notEqual(v,calls[i-1],path);
      return;
    }
    let actual=v;
    if(i%2) {
      const ctor=[ctx.Boolean,ctx.Number,ctx.String,null,ctx.Symbol][idx];
      assert.equal(Object.getPrototypeOf(v),ctor.prototype,path);
      assert.deepEqual(Reflect.ownKeys(v),idx===2?["0","1","2","length"]:[],path);
      actual=Reflect.apply(ctor.prototype.valueOf,v,[]);
      if(idx===4) assert.notEqual(actual,calls[i-1],path);
    }
    if(idx===4) {
      assert.equal(typeof actual,"symbol",path);
      assert.equal(actual.description,undefined,path);
    } else assert.equal(actual,[true,42,"foo"][idx],path);
  }
  try {
    patch(ctx.Intl,service,{
      construct(fn,args,target) {
        const i=calls.length;
        assert.ok(i<(pair?11:4),path);
        assert.equal(i,rows.length,path);
        assert.equal(inline,(pair?Math.floor(i/2):i)*keys.length,path);
        assert.equal(args.length,2,path);
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),pair?["en-US"]:[],path);
        input(i,args[1]);
        calls.push(args[1]);
        let ret;
        try { ret=Reflect.construct(fn,args,target); }
        catch(error) {
          assert.ok(pair && i===10,path);
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          errors++;
          throw error;
        }
        assert.ok(i!==10,path);
        assert.equal(Object.getPrototypeOf(ret),fn.prototype,path);
        assert.ok(!instances.includes(ret),path);
        instances.push(ret);
        return ret;
      }
    });
    patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        assert.equal(self,instances.at(-1),path);
        assert.equal(rows.length+1,calls.length,path);
        const obj=Reflect.apply(fn,self,args);
        const row=projected(ctx,path,obj,keys);
        if(pair) {
          if(rows.length%2) assert.deepEqual(row,rows.at(-1),path);
        } else assert.deepEqual(row,expected,path);
        rows.push(row);
        return obj;
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        const column=inline%keys.length,group=Math.floor(inline/keys.length);
        assert.equal(rows.length,(group+1)*(pair?2:1),path);
        assert.equal(args.length,pair?2:3,path);
        assert.equal(args[0],rows[pair?2*group:group][column],path);
        assert.equal(args[1],pair?rows[2*group+1][column]:expected[column],path);
        if(!pair) {
          assert.equal(args[2],"options argument "+String(calls[group])+
            " should yield the correct value for \""+keys[column]+"\"",path);
        }
        inline++;
        return Reflect.apply(fn,self,args);
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(errors,pair?1:0,path);
    assert.equal(inline,(pair?5:4)*keys.length,path);
    assert.equal(rows.length,pair?10:4,path);
    assert.equal(calls.length,pair?11:4,path);
    return calls.length;
  } finally {
    for(const restore of undo) restore();
  }
}
