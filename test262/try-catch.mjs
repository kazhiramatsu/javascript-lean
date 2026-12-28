import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/12.14-3.js",{"sha256":"8c7b425fe1446ee585aacaa350019c80b8110d585e5a43f4ab40152d1beb991d","kind":"string"}],
  ["test/language/statements/try/12.14-4.js",{"sha256":"400ec239e4c1ccf81be99a2eed5332b7d5e097bd4b7ab0d5acbc4c64a4c7adea","kind":"hoisted"}],
  ["test/language/statements/try/12.14-6.js",{"sha256":"0bb164412b6439cdab263dfe13547ad43dab17c9934848efee1abbd6abd66829","kind":"call"}],
  ["test/language/statements/try/12.14-7.js",{"sha256":"ec0ca6a08c77b7d87c9a7ee4e5b4a16b7a7981094fe888f75d0aedf47c5ab7c3","kind":"reference"}],
  ["test/language/statements/try/12.14-8.js",{"sha256":"5caafc4937def7c80b83c598da10527d3513874aa77ab701ede2c20c542484c1","kind":"field"}],
  ["test/language/statements/try/optional-catch-binding-lexical.js",{"sha256":"eda9180cdd8fd8b8edf472658a4c775fe1851f9e8fbd0b4b657bbe9b5b6b7693","kind":"lexical"}],
  ["test/language/statements/try/optional-catch-binding-throws.js",{"sha256":"20a082a6a47c279e6dd18c7d7b7b994eaa4dbef3b0eec2fdd0f0a27ffeeb2ac8","kind":"replace"}],
]);


function inRealm(ctx,expr) {
  return new Script(expr).runInContext(ctx,{timeout:1000});
}

function expectations(ctx,kind) {
  switch(kind) {
    case "string": return [["same","declaration in catch","declaration in catch"]];
    case "hoisted": case "call": return [["same",undefined,undefined]];
    case "field": return [["same",42,42]];
    case "reference": return [
      ["assert",true,"(expObj.foo == 1)"],
      ["assert",true,"e instanceof ReferenceError"],
    ];
    case "lexical": return [
      ["assert",true,"executed \x60catch\x60 block"],
      ["same",2,2],
      ["throws",inRealm(ctx,"ReferenceError")],
    ];
    case "replace": return [["throws",ctx.Test262Error]];
    default: assert.fail(kind);
  }
}

// Observe the original assertion calls and the actual single invocation
// inside assert.throws. Keep the expected constructor itself unwrapped.
export function orderedChecks(ctx,path,expected) {
  let calls=0;
  function watch(kind,fn) {
    return new Proxy(fn,{
      apply(original,receiver,args) {
        assert.ok(calls<expected.length,path);
        const [tag,...values]=expected[calls++];
        assert.equal(tag,kind,path);
        assert.equal(args.length,values.length+(kind==="throws" ? 1 : 0),path);
        for(let i=0;i<values.length;i++) assert.equal(args[i],values[i],path);
        let captured=0;
        if(kind==="throws") {
          const ctor=values[0];
          assert.equal(typeof args[1],"function",path);
          args[1]=new Proxy(args[1],{
            apply(callback,self,argv) {
              assert.equal(argv.length,0,path);
              try { return Reflect.apply(callback,self,argv); }
              catch (error) {
                assert.equal(error.constructor,ctor,path);
                captured++;
                throw error;
              }
            }
          });
        }
        const out=Reflect.apply(original,receiver,args);
        assert.equal(out,undefined,path);
        assert.equal(captured,kind==="throws"?1:0,path);
        return out;
      }
    });
  }
  ctx.assert.sameValue=watch("same",ctx.assert.sameValue);
  ctx.assert.throws=watch("throws",ctx.assert.throws);
  ctx.assert=watch("assert",ctx.assert);
  return ()=>assert.equal(calls,expected.length,path);
}

export const observer=makeObserver(cases,(ctx,row,mode,spec)=>{
  const { path }=row,{ kind }=spec;
  const names=["o","foo","e","expObj","catchAccessed","x","ranCatch","y"];
  for(const key of names) assert.equal(key in ctx,false,path);
  const checked=orderedChecks(ctx,path,expectations(ctx,kind));
  return result=>{
    assert.equal(result,undefined,path);
    checked();
    const bound=new Map();
    if(["hoisted","call","field","reference"].includes(kind)) {
      const o=ctx.o,desc=Object.getOwnPropertyDescriptor(o,"foo");
      assert.equal(Reflect.ownKeys(o).length,1,path);
      assert.ok(desc.writable && desc.enumerable && desc.configurable,path);
      bound.set("o",o);
      if(kind==="call") {
        assert.equal(typeof desc.value,"function",path);
        assert.notEqual(desc.value,ctx.foo,path);
        assert.equal(inRealm(ctx,"o.foo()"),42,path);
      } else assert.equal(desc.value,kind==="reference"?1:42,path);
    }
    switch(kind) {
      case "string": bound.set("foo","declaration in catch");break;
      case "hoisted": bound.set("foo",undefined);break;
      case "call":
        assert.equal(typeof ctx.foo,"function",path);
        assert.equal(inRealm(ctx,"foo()"),undefined,path);
        bound.set("foo",ctx.foo);
        break;
      case "field": bound.set("foo",1);break;
      case "reference":
        bound.set("catchAccessed",true);
        assert.equal(inRealm(ctx,"typeof expObj"),"undefined",path);
        break;
      case "lexical":
        assert.equal(inRealm(ctx,"x"),2,path);
        assert.equal(inRealm(ctx,"ranCatch"),true,path);
        assert.equal(inRealm(ctx,"typeof y"),"undefined",path);
        break;
      case "replace": break;
      default: assert.fail(kind);
    }
    bindings(ctx,path,names,bound);
    checked();
  };
});
