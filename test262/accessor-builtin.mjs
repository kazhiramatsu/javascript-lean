import assert from "node:assert/strict";
import { noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/property-accessors/S11.2.1_A3_T1.js",{"sha256":"614f4ca1539cff46f727bcc9c6d1b901d0281d22fbb11130f479469d7c466b51","profile":"accessorBuiltin","kind":"boolean","probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A3_T2.js",{"sha256":"0d0e6fc6aa59153ceba7e90a2cbca5447895c34c193301b0d347ed18014c8bb1","profile":"accessorBuiltin","kind":"number","probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A3_T3.js",{"sha256":"454ec81f64d8740198482368a09146ee4f7594617b4bdea83749813af0ae5ab1","profile":"accessorBuiltin","kind":"string","probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A3_T4.js",{"sha256":"d680f661c964fd89515c320021d30924b18124f39941d3371392568adb8b32b5","profile":"accessorBuiltin","kind":"undefined","probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A3_T5.js",{"sha256":"b5e43b64830a498aa152548844fc411940bd96673963834d17cd38320c4a9ab5","profile":"accessorBuiltin","kind":"null","probes":0}],
]);

const profiles = new Map([["accessorBuiltin",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

function observe(ctx,path,kind) {
  const events = [];
  const clear = noFailure(ctx,path);
  const errors = [];
  const root = kind === "boolean" ? ctx.Boolean.prototype :
    kind === "number" ? ctx.Number.prototype : ctx.String.prototype;
  const raw = root.valueOf;
  function wrap(name) {
    const target = root[name];
    root[name] = new Proxy(target,{
      apply(fn,self,args) {
        const event = {name,self,args:[...args]};
        events.push(event);
        event.result = Reflect.apply(fn,self,args);
        return event.result;
      }
    });
  }
  const error = ctx.TypeError;
  const instance = ctx.Function.prototype[Symbol.hasInstance];
  switch (kind) {
    case "boolean": wrap("toString"); break;
    case "number": wrap("toString"); wrap("toFixed"); break;
    case "string": wrap("charAt"); wrap("toString"); break;
    case "undefined":
    case "null":
      Object.defineProperty(error,Symbol.hasInstance,{configurable:true,
        value:new Proxy(instance,{
          apply(fn,self,args) {
            assert.equal(self,error,path);
            assert.equal(args.length,1,path);
            assert.equal(Object.getPrototypeOf(args[0]),error.prototype,path);
            const result = Reflect.apply(fn,self,args);
            assert.equal(result,true,path);
            errors.push(args[0]);
            return result;
          }
        })});
      break;
    default: assert.fail(path);
  }
  let at = 0;
  function expect(name,base,boxed,out,...args) {
    const event = events[at++];
    assert.ok(event,path);
    assert.equal(event.name,name,path);
    if (boxed) {
      assert.equal(typeof event.self,"object",path);
      assert.equal(Object.getPrototypeOf(event.self),root,path);
      assert.equal(Reflect.apply(raw,event.self,[]),base,path);
    } else assert.equal(event.self,base,path);
    assert.equal(event.args.length,args.length,path);
    for (let i=0;i<args.length;i++) assert.equal(event.args[i],args[i],path);
    assert.equal(event.result,out,path);
    return event.self;
  }
  return answer => {
    clear();
    assert.equal(answer,undefined,path);
    switch (kind) {
      case "boolean":
        expect("toString",true,false,"true");
        expect("toString",false,false,"false");
        expect("toString",true,true,"true");
        expect("toString",false,true,"false");
        break;
      case "number": {
        expect("toString",1,false,"1");
        expect("toFixed",1.1,false,"1.10000",5);
        expect("toString",1,false,"1");
        expect("toFixed",1,false,"1.00000",5);
        const a = expect("toString",1,true,"1");
        const b = expect("toFixed",1,true,"1.00000",5);
        assert.notEqual(a,b,path);
        break;
      }
      case "string": {
        expect("charAt","abc123",false,"3",5);
        expect("charAt","abc123",false,"a",0);
        const x = expect("charAt","abc123",true,"c",2);
        const y = expect("toString","abc123",true,"abc123");
        assert.equal(x,y,path);
        break;
      }
      case "undefined":
      case "null":
        assert.equal(errors.length,2,path);
        assert.notEqual(errors[0],errors[1],path);
        assert.equal(Reflect.has(ctx,"e"),false,path);
        break;
      default: assert.fail(path);
    }
    assert.equal(events.length,at,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const clear = noFailure(ctx,row.path);
  return result => {
    clear();
    assert.equal(result,undefined,row.path);
    trace(row,mode,spec,source,t => observe(t,row.path,spec.kind));
  };
}
export const accessorBuiltin = makeObserver(cases,monitor);
