import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Collator/subclassing.js",{
    service:"Collator",sha256:"bb2eba0cf6ef95b50b62e5517749ca975a5c022103f7bb436fa659f15d51d6ff"
  }],
  ["test/intl402/DateTimeFormat/subclassing.js",{
    service:"DateTimeFormat",sha256:"8063191830ce830f813bc9a367cf8eb7c9f432b1cab35b408baa906cdfe09950"
  }],
  ["test/intl402/NumberFormat/subclassing.js",{
    service:"NumberFormat",sha256:"62097edd45dd5419a926f1fbec7833b7b3bfe4a043f924b2800a2d2001ab6760"
  }],
  ["test/intl402/PluralRules/can-be-subclassed.js",{
    service:"PluralRules",sha256:"8e248265ea95e53d0d9a4a4535b5b635b4e50bf2c9a30f73f69405e4824a08cb"
  }],
]);

export const subclassMethodSite = path => files.has(path);

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export function intlSubclassMethodMetadata(row,profile) {
  const {path}=row,p=plan(path);
  assert.equal(profile,"intlSubclassMethod",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["compareArray.js"],["assert.js","sta.js","compareArray.js"],
      ["sloppy","strict"]],path);
}

const member=s=>s==="Collator"?"compare":s==="PluralRules"?"select":"format";
export function preflightIntlSubclassMethod(ctx,path) {
  const {service}=plan(path),C=ctx.Intl[service],name=member(service);
  const d=Object.getOwnPropertyDescriptor(C.prototype,name);
  assert.equal(typeof (service==="PluralRules"?d.value:d.get),"function",path);
  return 2;
}

function checkedOrder(path,values,rows) {
  // Compare the two complete sign tables independently of V8's sort
  // schedule and check stability including ties. The six strings are unique.
  const left=rows[0].original,right=rows[1].original;
  const compare=(x,y)=>Math.sign(Reflect.apply(left,undefined,[x,y]));
  for(const x of values) for(const y of values) {
    const sign=compare(x,y),other=Math.sign(Reflect.apply(right,undefined,[x,y]));
    assert.ok([-1,0,1].includes(sign)&&sign===other,path);
    assert.ok(sign===-compare(y,x),path);
    if(sign<=0) for(const z of values) {
      if(compare(y,z)<=0) assert.ok(compare(x,z)<=0,path);
    }
  }
  for(const {out,calls} of rows) {
    assert.ok(calls>0,path);
    assert.deepEqual(Array.from(out).sort(),values.slice().sort(),path);
    for(let i=0;i<out.length;i++) for(let j=i+1;j<out.length;j++) {
      const v=compare(out[i],out[j]);
      assert.ok(v<0 || (v===0 && values.indexOf(out[i])<values.indexOf(out[j])),path);
    }
  }
}

// Monitoring runs only in the second realm. No data, current time or
// comparator call sequence is prescribed by the instrumented Script.
export function traceIntlSubclassMethod(ctx,script,path) {
  const {service}=plan(path),C=ctx.Intl[service],name=member(service);
  const sort=name==="compare",plural=name==="select",date=service==="DateTimeFormat";
  const undo=[],rows=[],values=[];
  let locales,src,copy,active,checked=0,stamp,now;
  function patch(obj,k,hooks,field="value") {
    const d=Object.getOwnPropertyDescriptor(obj,k);
    Object.defineProperty(obj,k,{...d,[field]:new Proxy(d[field],hooks)});
    undo.unshift(()=>Object.defineProperty(obj,k,d));
  }
  function fresh(obj) {
    assert.equal(Object.getPrototypeOf(obj),ctx.Array.prototype,path);
    assert.ok(Array.isArray(obj),path);
  }
  function checkData() {
    if(sort) assert.deepEqual(values,["A","C","E","B","D","F"],path);
    else if(plural) assert.deepEqual(values,[1,5,12],path);
    else if(date) {
      assert.equal(values.length,3,path);
      assert.equal(Object.getPrototypeOf(values[0]),ctx.Date.prototype,path);
      assert.equal(Object.getPrototypeOf(values[2]),ctx.Date.prototype,path);
      assert.notEqual(values[0],values[2],path);
      assert.equal(ctx.Date.prototype.valueOf.call(values[0]),0,path);
      assert.equal(ctx.Date.prototype.valueOf.call(values[2]),626637420000,path);
      assert.equal(stamp,626637420000,path);
      assert.ok(Number.isSafeInteger(now) && Math.abs(now)<=8640000000000000,path);
      assert.equal(values[1],now,path);
    } else assert.deepEqual(values,[0,1,-1,-123456.789,-Infinity,NaN],path);
  }
  function visit(row,fn,self,args) {
    assert.equal(active,row,path);
    assert.equal(self,plural?row.value:undefined,path);
    if(sort) {
      assert.equal(args.length,2,path);
      for(const s of args) assert.ok(values.includes(s),path);
    } else {
      assert.equal(args.length,3,path);
      assert.equal(args[0],values[row.calls],path);
      assert.equal(args[1],row.calls,path);
      assert.equal(args[2],src,path);
    }
    const out=Reflect.apply(fn,self,args);
    assert.equal(typeof out,sort?"number":"string",path);
    if(sort) assert.ok(Number.isFinite(out),path);
    else row.answers.push(out);
    row.calls++;
    return out;
  }
  try {
    if(date) {
      patch(ctx.Date,"now",{
        apply(fn,self,args) {
          assert.equal(self,ctx.Date,path);
          assert.equal(args.length,0,path);
          assert.equal(now,undefined,path);
          assert.equal(stamp,undefined,path);
          now=Reflect.apply(fn,self,args);
          return now;
        }
      });
      patch(ctx.Date,"parse",{
        apply(fn,self,args) {
          assert.equal(self,ctx.Date,path);
          assert.deepEqual(Array.from(args),["1989-11-09T17:57:00Z"],path);
          assert.ok(Number.isFinite(now),path);
          assert.equal(stamp,undefined,path);
          stamp=Reflect.apply(fn,self,args);
          return stamp;
        }
      });
    }
    patch(ctx.Intl,service,{
      construct(fn,args,target) {
        assert.ok(rows.length<2,path);
        assert.equal(active,undefined,path);
        if(!rows.length) {
          assert.equal(target,ctx.Intl[service],path);
          assert.equal(args.length,1,path);
          locales=args[0];
          fresh(locales);
          src=ctx.a;
          fresh(src);
          assert.notEqual(src,locales,path);
          values.push(...src);
          checkData();
        } else {
          assert.ok(rows[0].out,path);
          assert.equal(Object.getPrototypeOf(target),ctx.Intl[service],path);
          assert.equal(Object.getPrototypeOf(target.prototype),C.prototype,path);
          assert.equal(args.length,2,path);
          assert.equal(args[0],locales,path);
          assert.equal(args[1],undefined,path);
        }
        assert.deepEqual(Array.from(locales),["tlh","id","en"],path);
        const value=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(value),target.prototype,path);
        assert.equal(Object.hasOwn(value,name),false,path);
        assert.ok(rows.every(x=>x.value!==value),path);
        rows.push({value,answers:[],calls:0});
        return value;
      }
    });
    if(sort) patch(ctx.Array.prototype,"slice",{
      apply(fn,self,args) {
        const out=Reflect.apply(fn,self,args);
        if(self!==src) return out;
        assert.equal(args.length,0,path);
        assert.equal(rows.length,1,path);
        assert.equal(copy,undefined,path);
        assert.equal(rows[0].callback,undefined,path);
        fresh(out);
        assert.notEqual(out,src,path);
        assert.deepEqual(Array.from(out),values,path);
        copy=out;
        return out;
      }
    });
    if(plural) patch(C.prototype,name,{
      get(fn,k,that) {
        const base=Reflect.get(fn,k,that);
        if(k!=="bind") return base;
        const row=rows.at(-1);
        assert.equal(base,ctx.Function.prototype.bind,path);
        return new Proxy(base,{
          apply(bind,self,args) {
            assert.equal(self,that,path);
            assert.equal(row.callback,undefined,path);
            assert.equal(args.length,1,path);
            assert.equal(args[0],row.value,path);
            row.callback=Reflect.apply(bind,self,args);
            return row.callback;
          }
        });
      },
      apply(fn,self,args) { return visit(rows.at(-1),fn,self,args); }
    });
    else patch(C.prototype,name,{
      apply(fn,self,args) {
        const row=rows.at(-1);
        assert.equal(self,row.value,path);
        assert.equal(args.length,0,path);
        assert.equal(row.callback,undefined,path);
        if(sort) assert.ok(copy,path);
        const original=Reflect.apply(fn,self,args);
        assert.equal(typeof original,"function",path);
        assert.ok(rows.every(x=>x.original!==original),path);
        row.original=original;
        row.callback=new Proxy(original,{
          apply(f,s,a) { return visit(row,f,s,a); }
        });
        return row.callback;
      }
    },"get");
    patch(ctx.Array.prototype,sort?"sort":"map",{
      apply(fn,self,args) {
        if(self!==src && self!==copy) return Reflect.apply(fn,self,args);
        const row=rows.at(-1);
        assert.ok(row && row.callback && !row.out && !active,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],row.callback,path);
        assert.equal(self,sort&&rows.length===1?copy:src,path);
        assert.deepEqual(Array.from(self),values,path);
        active=row;
        row.out=Reflect.apply(fn,self,args);
        active=undefined;
        fresh(row.out);
        if(sort) assert.equal(row.out,self,path);
        else {
          assert.equal(row.calls,values.length,path);
          assert.notEqual(row.out,src,path);
          assert.deepEqual(Array.from(row.out),row.answers,path);
          assert.deepEqual(Array.from(src),values,path);
        }
        for(let k=0;k<values.length;k++) {
          assert.deepEqual(Object.getOwnPropertyDescriptor(row.out,k),
            {value:row.out[k],writable:true,enumerable:true,configurable:true},path);
        }
        return row.out;
      }
    });
    patch(ctx.assert,"compareArray",{
      apply(fn,self,args) {
        assert.equal(++checked,1,path);
        assert.equal(rows.length,2,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],rows[1].out,path);
        assert.equal(args[1],rows[0].out,path);
        assert.notEqual(args[0],args[1],path);
        assert.deepEqual(Array.from(args[0]),Array.from(args[1]),path);
        return Reflect.apply(fn,self,args);
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(rows.length,2,path);
    assert.equal(checked,1,path);
    checkData();
    if(sort) checkedOrder(path,values,rows);
    return rows.length;
  } finally {
    for(const restore of undo) restore();
  }
}
