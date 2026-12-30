import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/Promise/bug-1287334.js",{"sha256":"fb73b86dd5fb63ae5ebecb3abfac0c0841622e2820832c79500587fcb4aef470","kind":"custom","probes":0,"profile":"smPromiseReaction"}],
  ["test/staging/sm/Promise/bug-1288382.js",{"sha256":"386672f90a218d1456bea8028cf7a519b06cc6fcdff52b3977c291d1d3bb6e6c","kind":"all","probes":0,"profile":"smPromiseReaction"}],
  ["test/staging/sm/Promise/bug-1289040.js",{"sha256":"a77ba5243eb879aa3653a7209e8f67893a1e83e2e9306191f4915fc0437e2f10","kind":"borrowed","probes":0,"profile":"smPromiseReaction","realms":1}],
  ["test/staging/sm/Promise/for-of-iterator-uses-getv.js",{"sha256":"5bff31858b4102d369a82d94da87060409dd1b613e8f670923c10ed36713b7d2","kind":"iterator","probes":6,"profile":"smPromiseGetV"}],
]);

const profiles = new Map([
  ["smPromiseReaction",{flags:[],modes:["sloppy","strict"]}],
  ["smPromiseGetV",{flags:["onlyStrict"],modes:["strict"]}],
]);
const { verifyEval, requireSource } = pinned(cases,profiles);
export function smPromiseProfile(path) { return cases.get(path)?.profile; }
export function validateSmPromise(row,profile) {
  const spec = cases.get(row.path), info = profiles.get(profile);
  assert.ok(spec && info,row.path);
  assert.equal(spec.profile,profile,row.path);
  assert.equal(spec.sha256,row.sha256,row.path);
  assert.equal(row.phase,"positive",row.path);
  assert.equal(row.type,null,row.path);
  assert.deepEqual(row.modes,info.modes,row.path);
  assert.deepEqual(row.flags,info.flags,row.path);
  assert.deepEqual(row.features,[],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js"],row.path);
  return spec;
}

const context = () => scriptContext({
  codeGeneration:{strings:false,wasm:false},microtaskMode:"afterEvaluate"
});

function data(obj,name,value,w,e,c,path) {
  const d = Object.getOwnPropertyDescriptor(obj,name);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.equal(d.value,value,path);
  assert.deepEqual([d.writable,d.enumerable,d.configurable],[w,e,c],path);
}

// Observe a supplied constructor's call to the capability executor.
// Neither no-op resolution nor an ignored rejection can hide the log.
function instrumentConstructor(C,events,path,wrapResolve) {
  let pair;
  const wrapped = new Proxy(C,{
    construct(target,args,newTarget) {
      assert.equal(newTarget,wrapped,path);
      assert.equal(args.length,1,path);
      const executor=args[0];
      assert.equal(typeof executor,"function",path);
      assert.equal(executor.length,2,path);
      events.push("construct");
      const capture = new Proxy(executor,{
        apply(fn,receiver,supplied) {
          assert.equal(receiver,undefined,path);
          assert.equal(supplied.length,2,path);
          assert.notEqual(supplied[0],supplied[1],path);
          pair=supplied.map((f,i)=>{
            assert.equal(typeof f,"function",path);
            return new Proxy(f,{
              apply(method,self,values) {
                events.push([i ? "reject":"resolve",self,...values]);
                return Reflect.apply(method,self,values);
              }
            });
          });
          events.push("capture");
          return Reflect.apply(fn,receiver,pair);
        }
      });
      const result = Reflect.construct(target,[capture],newTarget);
      assert.equal(Object.getPrototypeOf(result),target.prototype,path);
      assert.ok(pair,path);
      return result;
    },
    get(target,key,receiver) {
      const value=Reflect.get(target,key,receiver);
      if (!wrapResolve || key!=="resolve") return value;
      events.push("getResolve");
      return new Proxy(value,{
        apply(method,C,args) {
          assert.equal(C,wrapped,path);
          assert.deepEqual([...args],[null],path);
          const obj=Reflect.apply(method,C,args);
          events.push("callResolve");
          obj.then=new Proxy(obj.then,{
            apply(then,self,handlers) {
              assert.equal(self,obj,path);
              assert.equal(handlers.length,2,path);
              assert.equal(typeof handlers[0],"function",path);
              assert.equal(handlers[0].length,1,path);
              assert.notEqual(handlers[0],pair[0],path);
              assert.equal(handlers[1],pair[1],path);
              events.push("callThen");
              const out=Reflect.apply(then,self,handlers);
              assert.equal(out,undefined,path);
              return out;
            }
          });
          return obj;
        }
      });
    }
  });
  return wrapped;
}

function reaction(ctx,foreign,read,path,custom) {
  const owner=custom ? ctx : foreign;
  const events=[];
  // Put the wrapper in the handler's own realm to retain its job queue.
  const callback=read('"use strict"; (function(f,note){return function(){ note(this,arguments.length,arguments[0]); return Reflect.apply(f,this,arguments); };})');
  let species, value;
  if (custom) {
    ctx.Object.defineProperty=new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        const [C,key,desc]=args;
        assert.equal(C,ctx.Promise,path);
        assert.equal(key,ctx.Symbol.species,path);
        assert.equal(desc.value,ctx.FakeCtor,path);
        species=instrumentConstructor(ctx.FakeCtor,events,path,false);
        return Reflect.apply(fn,self,[C,key,{value:species}]);
      }
    });
  }
  const proto=owner.Promise.prototype;
  proto.then=new Proxy(proto.then,{
    apply(fn,self,args) {
      assert.equal(self,custom ? ctx.promise : ctx.p1,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      events.push("then");
      value=Reflect.apply(fn,self,[callback(args[0],(receiver,n,x)=>{
        events.push(["reaction",receiver,n,x]);
      })]);
      events.push("returned");
      return value;
    }
  });
  return output=>{
    const first=["then"];
    if (custom) first.push("construct","capture");
    first.push("returned",["reaction",undefined,1,1]);
    if (custom) first.push(["resolve",undefined,undefined]);
    assert.deepEqual(events,first,path);
    assert.equal(value,custom ? output : ctx.p2,path);
    if (custom) assert.equal(ctx.Promise[ctx.Symbol.species],species,path);
  };
}

function customAll(ctx,path) {
  const events=[];
  let value;
  ctx.Promise.all=new Proxy(ctx.Promise.all,{
    apply(fn,C,args) {
      assert.equal(typeof C,"function",path);
      assert.equal(args.length,1,path);
      assert.deepEqual([...args[0]],[null],path);
      value=Reflect.apply(fn,instrumentConstructor(C,events,path,true),args);
      assert.equal(Object.getPrototypeOf(value),C.prototype,path);
      events.push("returnAll");
      return value;
    }
  });
  return output=>{
    assert.equal(output,value,path);
    assert.deepEqual(events,["construct","capture","getResolve","callResolve","callThen","returnAll"],path);
  };
}

function iterator(ctx,path,settlement) {
  const events=[], promises=[], methods=new Set(), returns=new Set();
  const check = sameChecks(ctx,path,Array.from({length:6},()=>["number","number"]));
  ctx.Object.defineProperty=new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,[proto,symbol,desc]) {
      assert.equal(proto,ctx.Number.prototype,path);
      assert.equal(symbol,ctx.Symbol.iterator,path);
      assert.equal(desc.configurable,true,path);
      const getter=new Proxy(desc.get,{
        apply(get,receiver,args) {
          assert.equal(receiver,0,path);
          assert.equal(args.length,0,path);
          events.push("get");
          const closure=Reflect.apply(get,receiver,args);
          assert.equal(typeof closure,"function",path);
          methods.add(closure);
          return new Proxy(closure,{
            apply(call,receiver,args) {
              assert.equal(receiver,0,path);
              assert.equal(args.length,0,path);
              events.push("call");
              const value=Reflect.apply(call,receiver,args);
              assert.equal(value,ctx.emptyIterator,path);
              return value;
            }
          });
        }
      });
      return Reflect.apply(fn,self,[proto,symbol,{...desc,get:getter}]);
    }
  });
  const expected=[];
  for (const method of ["all","allSettled","race"]) {
    expected.push(method,"get","call","next","returned");
    ctx.Promise[method]=new Proxy(ctx.Promise[method],{
      apply(fn,self,args) {
        assert.equal(self,ctx.Promise,path);
        assert.deepEqual([...args],[0],path);
        if (method==="all") {
          ctx.emptyIterator.next=new Proxy(ctx.emptyIterator.next,{
            apply(next,iterator,args) {
              assert.equal(iterator,ctx.emptyIterator,path);
              assert.equal(args.length,0,path);
              const obj=Reflect.apply(next,iterator,args);
              data(obj,"done",true,true,true,true,path);
              assert.deepEqual(Reflect.ownKeys(obj),["done"],path);
              returns.add(obj);
              events.push("next");
              return obj;
            }
          });
        }
        events.push(method);
        const outcome=Reflect.apply(fn,self,args);
        events.push("returned");
        promises.push(outcome);
        return outcome;
      }
    });
  }
  return output=>{
    check();
    assert.deepEqual(events,expected,path);
    assert.equal(methods.size,3,path);
    assert.equal(returns.size,3,path);
    assert.equal(new Set(promises).size,3,path);
    assert.equal(output,promises[2],path);
    const arrays=[];
    for (const promise of promises.slice(0,2)) {
      const value=settlement(promise);
      assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
      assert.ok(Array.isArray(value),path);
      assert.equal(value.length,0,path);
      arrays.push(value);
    }
    assert.notEqual(arrays[0],arrays[1],path);
  };
}

function execute(row,source,spec,mode,harness,trace) {
  const {path}=row;
  const ctx=context();
  const run=(code,filename)=>new Script(code,{filename}).runInContext(ctx,{timeout:1000});
  const read=code=>run(code,path+"#control");
  let foreign,created=0;
  if (spec.realms) {
    foreign=context();
    assert.notEqual(ctx.Promise,foreign.Promise,path);
    assert.notEqual(ctx.Promise.prototype,foreign.Promise.prototype,path);
    const host=Object.freeze({createRealm(){
      assert.equal(++created,1,path);
      return Object.freeze({global:foreign});
    }});
    Object.defineProperty(ctx,"$262",{value:host});
  }
  for (const name of row.harness) run(harness.get(name),name);
  // Retain the native method before the borrowed-then assignment.
  // Subscriptions are added only after the original Script has drained.
  const subscribe=read('((then,apply)=>p=>{ const rows=[]; apply(then,p,[x=>{rows.push([true,x])},x=>{rows.push([false,x])}]); return rows; })(Promise.prototype.then,Reflect.apply)');
  const settlement=(p,stillPending=false)=>{
    assert.equal(Object.getPrototypeOf(p),ctx.Promise.prototype,path);
    const rows=subscribe(p);
    read("void 0");
    assert.equal(rows.length,stillPending ? 0 : 1,path);
    if (stillPending) return;
    assert.equal(rows[0][0],true,path);
    return rows[0][1];
  };
  let check;
  if (trace) {
    if (spec.kind==="all") check=customAll(ctx,path);
    else if (spec.kind==="iterator") check=iterator(ctx,path,settlement);
    else check=reaction(ctx,foreign,read,path,spec.kind==="custom");
  }
  const output=run((mode==="strict" ? '"use strict";\n' : "")+source,path);
  assert.equal(created,spec.realms ?? 0,path);
  if (trace) check(output);
  switch(spec.kind) {
    case "custom": {
      const C=ctx.FakeCtor;
      assert.equal(typeof C,"function",path);
      assert.equal(Object.getPrototypeOf(output),C.prototype,path);
      assert.equal(Object.getPrototypeOf(ctx.promise),ctx.Promise.prototype,path);
      assert.deepEqual(Reflect.ownKeys(output),[],path);
      if (!trace) data(ctx.Promise,ctx.Symbol.species,C,false,false,true,path);
      break;
    }
    case "borrowed":
      assert.equal(output,foreign.Promise.prototype.then,path);
      assert.equal(ctx.Promise.prototype.then,output,path);
      assert.equal(ctx.global,foreign,path);
      assert.notEqual(ctx.p1,ctx.p2,path);
      assert.equal(settlement(ctx.p1),1,path);
      assert.equal(settlement(ctx.p2),undefined,path);
      break;
    case "all": {
      const P=Object.getPrototypeOf(output);
      const C=P.constructor;
      assert.notEqual(P,ctx.Promise.prototype,path);
      assert.equal(Object.getPrototypeOf(P),ctx.Object.prototype,path);
      assert.equal(C.prototype,P,path);
      assert.equal(typeof C.resolve,"function",path);
      assert.deepEqual(Reflect.ownKeys(output),[],path);
      break;
    }
    case "iterator": {
      const d=Object.getOwnPropertyDescriptor(ctx.Number.prototype,ctx.Symbol.iterator);
      assert.equal(typeof d.get,"function",path);
      assert.equal(d.set,undefined,path);
      assert.equal(d.enumerable,false,path);
      assert.equal(d.configurable,true,path);
      // Checkpoint only. The Lean machine establishes the closed-state claim.
      settlement(output,true);
      break;
    }
    default: assert.fail(path);
  }
}

export function observeSmPromise({row,source,profile},harness) {
  const spec=validateSmPromise(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    execute(row,source,spec,mode,harness,false);
    execute(row,source,spec,mode,harness,true);
  }
  return row.modes.length;
}
