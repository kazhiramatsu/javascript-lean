import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings, instrument } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/bitwise-not/S11.4.8_A2.2_T1.js",{"sha256":"dd982536011217a53a458b1098032c1daa8e36ee42b3a84efb75ee37bb4c2f57","kind":"complement","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/bitwise-not/S9.5_A3.1_T4.js",{"sha256":"2f6bce29e0e817cd54e1c1d59cd441ab432f457f9cf25365315eda9874e88843","kind":"complementExpected","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/logical-not/S11.4.9_A2.2_T1.js",{"sha256":"6f8ba16ef2dc926e573e594490e8d7b627b70e8b65d8fd2d376f1e2a09e7c0fa","kind":"logical","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/right-shift/S11.7.2_A2.2_T1.js",{"sha256":"190e27477f2f6fce404d5d5e7c29ae231fb80baf4245ce1fa58a8ce8531f9235","kind":"signed","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/unary-minus/S11.4.7_A2.2_T1.js",{"sha256":"d360ad78b4ef6aea76303db77f64ad6a6af213faf6d204393040ebcc11180fdd","kind":"minus","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/unary-plus/S11.4.6_A2.2_T1.js",{"sha256":"6035cee3c8619e73223540c67492ce148e2ca0a0e49118fcc08f98504c2a57db","kind":"plus","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/unsigned-right-shift/S11.7.3_A2.2_T1.js",{"sha256":"1f224f0b40e9f266ef7b7ca141c8878de790fd8e5319818a715bde36dc516ff4","kind":"unsigned","probes":8,"profile":"operatorHooks"}],
  ["test/language/expressions/unsigned-right-shift/S9.6_A3.1_T4.js",{"sha256":"c7b15146023b7c6538d29c137cea1d4dff6fe927fff7ddc7b6830e71a2ba45e2","kind":"unsignedNamed","probes":8,"profile":"operatorHooks"}],
]);

function checkMethod(ctx,path,o,fields) {
  assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(o),fields,path);
  for (const name of fields) {
    const f = o[name];
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),ctx.Function.prototype,path);
    expectData(path,o,name,f,true,true,true);
    expectData(path,f,"length",0,false,false,true);
    expectData(path,f,"name",name,false,false,true);
  }
}

function shifted(kind) {
  return kind === "signed" || kind === "unsigned";
}

function detail(row,mode,spec,source) {
  const { path } = row;
  const { kind } = spec;
  const logical = kind === "logical";
  const records = [], installed = [], objects = [], fresh = new Set();
  let kinds = 0;
  const change = (o,k,d) => {
    const old = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,d);
    installed.push([o,k,old]);
  };
  try {
    instrument(row,mode,spec,source,ctx=>{
      const root = ctx.Object.prototype;
      function visit(o) {
        const i = objects.length;
        assert.ok(i < spec.probes && !objects.includes(o),path);
        objects.push(o);
        const names = i===0 ? ["valueOf"] : i===4 ? ["toString"] : ["valueOf","toString"];
        checkMethod(ctx,path,o,names);
        for (const name of names) {
          const old = Object.getOwnPropertyDescriptor(o,name);
          change(o,name,{...old,value:new Proxy(old.value,{
            apply(fn,self,args) {
              assert.equal(self,o,path);
              assert.equal(args.length,0,path);
              let value;
              try {
                value = Reflect.apply(fn,self,args);
              } catch (e) {
                assert.equal(e,"error",path);
                records.push([i,name,"threw"]);
                throw e;
              }
              if (typeof value === "object") {
                assert.equal(Object.getPrototypeOf(value),root,path);
                assert.deepEqual(Reflect.ownKeys(value),[],path);
                assert.ok(!fresh.has(value),path);
                fresh.add(value);
                records.push([i,name,"fresh"]);
                return value;
              }
              records.push([i,name,value]);
              return value;
            }
          })});
        }
      }
      const method = Object.getOwnPropertyDescriptor(root,"valueOf");
      change(root,"valueOf",{...method,value:new Proxy(method.value,{
        apply(fn,self,args) {
          assert.equal(args.length,0,path);
          const out = Reflect.apply(fn,self,args);
          assert.equal(out,self,path);
          records.push([objects.indexOf(self),"inherited"]);
          return out;
        }
      })});
      const toPrimitive = Symbol.toPrimitive;
      assert.equal(Object.hasOwn(root,toPrimitive),false,path);
      change(root,toPrimitive,{configurable:true,get(){
        assert.equal(logical,false,path);
        visit(this);
        return undefined;
      }});
      if (logical) {
        let active;
        change(ctx,"object",{configurable:true,get(){ return active; },
          set(value){ visit(value); active = value; }});
      }
      const check = ctx.Function.prototype[Symbol.hasInstance];
      assert.equal(Object.hasOwn(ctx.TypeError,Symbol.hasInstance),false,path);
      change(ctx.TypeError,Symbol.hasInstance,{configurable:true,value(value) {
        assert.equal(this,ctx.TypeError,path);
        assert.equal(Object.getPrototypeOf(value),ctx.TypeError.prototype,path);
        const answer = Reflect.apply(check,this,[value]);
        assert.equal(answer,true,path);
        kinds++;
        return answer;
      }});
      return result=>{
        assert.equal(result,undefined,path);
        assert.equal(objects.length,spec.probes,path);
        assert.equal(kinds,logical ? 0 : 1,path);
        if (!shifted(kind)) assert.equal(ctx.object,objects.at(-1),path);
        const first = shifted(kind) ? -4 : kind === "minus" ? -1 : 1;
        const second = kind === "minus" ? -1 : 1;
        assert.deepEqual(records,logical ? [] : [
          [0,"valueOf",first],[1,"valueOf",first],[2,"valueOf",first],[3,"valueOf",first],
          [4,"inherited"],[4,"toString",second],
          [5,"valueOf","fresh"],[5,"toString",second],
          [6,"valueOf","threw"],[7,"valueOf","fresh"],[7,"toString","fresh"]
        ],path);
        assert.equal(fresh.size,logical ? 0 : 3,path);
        for (const o of objects) assert.ok(!fresh.has(o),path);
      };
    });
  } finally {
    for (const [o,k,old] of installed.reverse()) {
      if (old) Object.defineProperty(o,k,old);
      else Reflect.deleteProperty(o,k);
    }
  }
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  assert.equal(Object.hasOwn(ctx,"object"),false,path);
  const done = noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    done();
    const named = !shifted(spec.kind);
    bindings(ctx,path,["object"],new Map(named ? [["object",ctx.object]] : []));
    if (named) checkMethod(ctx,path,ctx.object,["valueOf","toString"]);
    detail(row,mode,spec,source);
  };
}

export const operatorHooks = makeObserver(cases,monitor);
