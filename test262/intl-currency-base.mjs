import assert from "node:assert/strict";
import {hookNumberUnit,unitOptions} from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/test-option-currency.js","21fe9494ba63f2e51a8e15283ed7317987606cbb03a2707f284992199fe95c14"],
  ["test/intl402/NumberFormat/throws-for-currency-style-without-currency-option.js","34a1a50cf646a269ff68137500ac264fb4ffd6da6b7b2872ed94f0db89057e66"]
]);
export const intlCurrencyBaseSite=path=>paths.has(path);
export function intlCurrencyBaseMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.equal(profile,"intlCurrencyBase",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],
      ["sloppy","strict"]],path);
}

export function preflightIntlCurrencyBase(ctx,path) {
  assert.ok(paths.has(path),path);
  const locale=new ctx.Intl.NumberFormat().resolvedOptions().locale;
  assert.match(locale,/^(?:ab|af|de|en|ff|fr|pt|th|zu)(?:-(?:BR|CA|CD|RT|TH|US))?$/,path);
  assert.equal(ctx.getLocaleBaseName(locale),locale,path);
  for(const suffix of ["","-u-cu-krw"]) {
    const name=locale+suffix;
    assert.equal(ctx.isCanonicalizedStructurallyValidLanguageTag(name),true,path);
    assert.deepEqual(Array.from(ctx.Intl.getCanonicalLocales(name)),[name],path);
    const selected=new ctx.Intl.NumberFormat([name]).resolvedOptions();
    assert.equal(selected.locale,locale,path);
    assert.equal("currency" in selected,false,path);
  }
  return locale;
}

function missingInputs() {
  const text="Throws TypeError when currency code is not specified";
  return [false,true].map(full=>({
    good:false, money:true, full, msg:text+(full?
      "; Currenty code from Unicode locale extension sequence is ignored.":".")
  }));
}

function collect(ctx,patch,events,path) {
  const rows=[], seen=new Map();
  for(const [name,good,expected] of [
    ["validValues",true,["CNY","USD","EUR","IDR","jpy"]],
    ["invalidValues",false,["$","SFr.","US$","ßP"]]
  ]) {
    const values=ctx[name];
    assert.equal(Object.getPrototypeOf(values),ctx.Array.prototype,path);
    assert.equal(values.length,expected.length+1,path);
    assert.deepEqual(Array.from(values).slice(0,-1),expected,path);
    const obj=values[expected.length];
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(obj),["toString"],path);
    assert.ok(!seen.has(obj),path);
    const result=good?"INR":undefined;
    seen.set(obj,result);
    patch(obj,"toString",{
      apply(fn,self,args) {
        assert.equal(self,obj,path);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,result,path);
        events.push([self,"toString"]);
        return out;
      }
    });
    for(const value of values) {
      const method=value===obj;
      const text=method?String(result):value;
      for(const full of [false,true]) for(const money of [true,false]) {
        const msg=good?"Incorrect resolved currency with "+(full?"-u-cu- and ":"")+
          (money?"":"non-")+"currency style.":"Invalid currency value "+text+" was not rejected.";
        rows.push({good,full,money,value,text,msg,method});
      }
    }
  }
  patch(ctx.Object.prototype,"valueOf",{
    apply(fn,self,args) {
      const out=Reflect.apply(fn,self,args);
      if(seen.has(self)) {
        assert.equal(args.length,0,path);
        assert.equal(out,self,path);
        events.push([self,"valueOf"]);
      }
      return out;
    }
  });
  return rows;
}

function consume(events,row,expected,path) {
  assert.equal(events.length,expected.length,path);
  for(const [i,k] of expected.entries()) {
    assert.equal(events[i][0],row.value,path);
    assert.equal(events[i][1],k,path);
  }
  events.length=0;
}

export function traceIntlCurrencyBase(ctx,script,path) {
  const locale=preflightIntlCurrencyBase(ctx,path);
  const missing=path.includes("without-currency");
  const C=ctx.Intl.NumberFormat, undo=[], events=[], seen=new Set();
  const patch=(o,k,hooks)=>hookNumberUnit(undo,o,k,hooks,path);
  let phase="default", index=0, rows, current;
  function next() {
    index++;
    phase=index===rows.length?"done":rows[index].good?"good":"throws";
  }
  function fresh(obj) {
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  try {
    patch(ctx,"getLocaleBaseName",{
      apply(fn,self,args) {
        assert.equal(phase,"helper",path);
        assert.deepEqual(Array.from(args),[locale],path);
        const tag=Reflect.apply(fn,self,args);
        assert.equal(tag,locale,path);
        rows=missing?missingInputs():collect(ctx,patch,events,path);
        phase=missing?"throws":"good";
        return tag;
      }
    });
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"throws",path);
        const row=rows[index];
        assert.equal(args.length,3,path);
        assert.equal(args[0],missing?ctx.TypeError:ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[2],row.msg,path);
        consume(events,row,row.method?["valueOf","toString"]:[],path);
        phase="bad";
        const out=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        next();
        return out;
      }
    });
    patch(ctx.Intl,"NumberFormat",{
      construct(fn,args,target) {
        assert.equal(target,ctx.Intl.NumberFormat,path);
        if(phase==="default") {
          assert.equal(args.length,0,path);
          current=Reflect.construct(fn,args,target);
          fresh(current);
          phase="initial";
          return current;
        }
        const row=rows[index];
        assert.equal(phase,row.good?"good":"bad",path);
        assert.equal(args.length,2,path);
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),[locale+(row.full?"-u-cu-krw":"")],path);
        const record=row.money?{style:"currency"}:{};
        if(!missing) record.currency=row.value;
        if(row.method) assert.equal(args[1].currency,row.value,path);
        const {options,check}=unitOptions(ctx,path,args[1],record,row.good?null:"currency");
        try {
          current=Reflect.construct(fn,[args[0],options],target);
        } catch(error) {
          check();
          consume(events,row,row.method?["toString"]:[],path);
          assert.equal(row.good,false,path);
          const expected=missing?ctx.TypeError:ctx.RangeError;
          assert.equal(Object.getPrototypeOf(error),expected.prototype,path);
          assert.equal(error.constructor,expected,path);
          fresh(error);
          phase="caught";
          throw error;
        }
        check();
        consume(events,row,row.method?["toString"]:[],path);
        assert.equal(row.good,true,path);
        assert.equal(Object.getPrototypeOf(current),C.prototype,path);
        fresh(current);
        phase="resolve";
        return current;
      }
    });
    patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        const init=phase==="initial";
        if(!init) assert.equal(phase,"resolve",path);
        assert.equal(self,current,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        fresh(result);
        assert.equal(result.locale,locale,path);
        if(init) phase="helper";
        else {
          const row=rows[index];
          assert.equal(result.style,row.money?"currency":"decimal",path);
          if(row.money) assert.deepEqual(Object.getOwnPropertyDescriptor(result,"currency"),
            {value:row.text.toUpperCase(),writable:true,enumerable:true,configurable:true},path);
          else assert.equal("currency" in result,false,path);
          phase=row.money?(row.method?"upper":"string"):"compare";
        }
        return result;
      }
    });
    if(!missing) {
      patch(ctx.String.prototype,"toString",{
        apply(fn,self,args) {
          if(phase==="string") {
            assert.equal(self,rows[index].value,path);
            assert.equal(args.length,0,path);
            phase="upper";
          }
          return Reflect.apply(fn,self,args);
        }
      });
      patch(ctx.String.prototype,"toUpperCase",{
        apply(fn,self,args) {
          assert.equal(phase,"upper",path);
          const row=rows[index];
          consume(events,row,row.method?["toString"]:[],path);
          assert.equal(self,row.text,path);
          assert.equal(args.length,0,path);
          const out=Reflect.apply(fn,self,args);
          assert.equal(out,row.text.toUpperCase(),path);
          phase="compare";
          return out;
        }
      });
      patch(ctx.assert,"sameValue",{
        apply(fn,self,args) {
          assert.equal(phase,"compare",path);
          const row=rows[index];
          const expected=row.money?row.text.toUpperCase():undefined;
          assert.deepEqual(Array.from(args),[expected,expected,row.msg],path);
          const out=Reflect.apply(fn,self,args);
          next();
          return out;
        }
      });
    }
    assert.equal(script.runInContext(ctx,{timeout:2800}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(ctx.defaultLocale,locale,path);
    assert.equal(index,missing?2:44,path);
    assert.equal(events.length,0,path);
    return index+1;
  } finally {
    for(const restore of undo) restore();
  }
}
