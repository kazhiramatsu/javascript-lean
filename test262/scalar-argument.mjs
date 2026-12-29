import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Boolean/S15.6.1.1_A1_T4.js",{"sha256":"468300148d2e5da04d41c87bf1ef2261416a3f5e034c6df4d3547d7c109ffe03","kind":"hoist","probes":10,"profile":"scalarArgument","dynamic":false}],
  ["test/built-ins/Boolean/S9.2_A1_T1.js",{"sha256":"bf3acb6e16632329e5f37ea8d6577a28ec8b433fe74d6b711048ba515acb40dc","kind":"direct","probes":4,"profile":"scalarArgument","dynamic":true}],
  ["test/built-ins/Boolean/S9.2_A6_T1.js",{"sha256":"0f1e2596ef3893db668950d5d831dff4ad64baa72f6aaaadf946fff820e92088","kind":"construct","probes":19,"profile":"scalarArgument","dynamic":true}],
  ["test/built-ins/Boolean/symbol-coercion.js",{"sha256":"6032867caedc6bebda0725a6317063d0425cb3769ad8c7eb106cba85b387cde3","kind":"symbol","probes":1,"profile":"scalarArgument","dynamic":false}],
  ["test/built-ins/Number/isFinite/arg-is-not-number.js",{"sha256":"060d9e445b3101518dc8c761d3ef8b2c1a1b3840951eaeeeaeed08644c48048b","kind":"isFinite","probes":9,"profile":"scalarArgument","dynamic":false}],
  ["test/built-ins/Number/isInteger/arg-is-not-number.js",{"sha256":"fd7a0b131c4abb574eed1fab513dacaffef9b51d9c40ecb4a0de5bc0c9a1136c","kind":"isInteger","probes":9,"profile":"scalarArgument","dynamic":false}],
  ["test/built-ins/Number/isNaN/arg-is-not-number.js",{"sha256":"ff77e7f611376eb64cdf07a055dd51921ee27ac019d2f91c64e84724364e5fc3","kind":"isNaN","probes":9,"profile":"scalarArgument","dynamic":false}],
  ["test/built-ins/Number/isSafeInteger/arg-is-not-number.js",{"sha256":"cd5fe762ebcef5368960b9c8039a4d8a765505d39d4f896a89d3075f6acd4b3f","kind":"isSafeInteger","probes":9,"profile":"scalarArgument","dynamic":false}],
]);

const profile = "scalarArgument";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;
function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


const creation = [
  ["Object"],["String",""],["String"],["Boolean",true],["Boolean",false],["Boolean"],
  ["Array"],["Number"],["Number",-0],["Number",0],["Number"],["Number",NaN],
  ["Number",-1],["Number",1],["Number",Infinity],["Number",-Infinity],
  ["Function"],["Date"],["Date",0]
];

function capture(ctx,path,spec,instrument,mode) {
  const {Boolean:B,Number:N,Symbol:S,Function:F,eval:originalEval} = ctx;
  const {kind,probes} = spec;
  const numeric = kind.startsWith("is"), nan = kind === "isNaN";
  const selfValue = N.prototype.valueOf;
  const strict = mode === "strict";
  const check = (value,expected) => assert.equal(value,expected,path);
  const absent = key => check(Object.hasOwn(ctx,key),false);
  const checkBinding = (k,value,configurable) => {
    const d = Object.getOwnPropertyDescriptor(ctx,k);
    assert.ok(d,path);
    check(d.value,value);
    check(d.writable,true);
    check(d.enumerable,true);
    check(d.configurable,configurable);
  };
  absent("x");
  absent("sym");
  let calls = 0, asserted = 0, constructed = 0, valueOf = 0, symbols = 0;
  let current, symbol;
  const fresh = new Set();
  function constructing(fn,args,newTarget) {
    const plan = creation[constructed++];
    assert.ok(plan,path);
    const [name,...expected] = plan;
    check(fn.name,name);
    assert.deepEqual([...args],expected,path);
    current = Reflect.construct(fn,args,newTarget);
    check(Object.getPrototypeOf(current),fn.prototype);
    check(fresh.has(current),false);
    fresh.add(current);
    if (name === "Function") {
      check(typeof current,"function");
      check(current.length,0);
      check(Object.getPrototypeOf(current),F.prototype);
    }
    if (name === "Number") check(Reflect.apply(selfValue,current,[]),expected[0] ?? 0);
    if (name === "Boolean") check(Reflect.apply(B.prototype.valueOf,current,[]),expected[0] ?? false);
    if (name === "Array") check(current.length,0);
    if (name === "Date" && args.length) check(current.getTime(),0);
    return current;
  }
  function boolCall(fn,self,args) {
    const i = calls++;
    check(asserted,i);
    check(args.length,kind === "direct" && i===3 ? 0 : 1);
    if (kind === "hoist") {
      checkBinding("x",undefined,false);
      check(args[0],i===6 || i===7 ? null : undefined);
    } else if (kind === "direct") {
      check(ctx.eval,originalEval);
      check(args[0],undefined);
      if (!strict && i>=2) checkBinding("x",undefined,true);
      else absent("x");
    } else if (kind === "construct") {
      check(constructed,i+1);
      check(args[0],current);
    } else {
      check(kind,"symbol");
      check(args[0],symbol);
      check(typeof symbol,"symbol");
      checkBinding("sym",symbol,false);
    }
    const result = Reflect.apply(fn,self,args);
    check(result,kind === "symbol" || kind === "construct");
    return result;
  }
  if (instrument) {
    if (kind === "construct") {
      for (const name of ["Object","String","Array","Number","Function","Date"]) {
        ctx[name] = new Proxy(ctx[name],{construct:constructing});
      }
    }
    if (numeric || kind === "symbol") {
      track(ctx,"Symbol",(fn,self,args) => {
        check(fn,S);
        check(args.length,numeric ? 1 : 0);
        if (numeric) check(args[0],"1");
        symbol = Reflect.apply(fn,self,args);
        symbols++;
        check(typeof symbol,"symbol");
        return symbol;
      });
    }
    if (kind === "symbol") {
      track(B.prototype,"valueOf",(fn,self,args) => {
        check(self,true);
        check(args.length,0);
        const out = Reflect.apply(fn,self,args);
        check(out,true);
        valueOf++;
        return out;
      });
    }
    if (numeric) {
      track(N,kind,(fn,self,args) => {
        const i = calls++;
        check(self,N);
        check(asserted,i);
        check(args.length,i===8 ? 0 : 1);
        const x = args[0];
        switch (i) {
          case 0: check(x,nan ? "NaN" : "1"); break;
          case 1:
            check(Object.getPrototypeOf(x),ctx.Array.prototype);
            check(x.length,1);
            check(x[0],nan ? NaN : 1);
            break;
          case 2:
            check(Object.getPrototypeOf(x),N.prototype);
            check(Reflect.apply(selfValue,x,[]),nan ? NaN : 42);
            break;
          case 3: check(x,false); break;
          case 4: check(x,true); break;
          case 5: case 8: check(x,undefined); break;
          case 6: check(x,null); break;
          case 7: check(x,symbol); check(typeof x,"symbol"); break;
          default: assert.fail(path+" extra Number call");
        }
        const result = Reflect.apply(fn,self,args);
        check(result,false);
        return result;
      });
    } else ctx.Boolean = new Proxy(B,{apply:boolCall,construct:constructing});
    track(ctx.assert,"sameValue",(fn,self,args) => {
      const i = asserted++;
      check(calls,i+1);
      const expected = kind === "hoist" && i%2===0 ? "boolean"
        : kind==="construct" || kind==="symbol";
      check(args[0],expected);
      check(args[1],expected);
      const value = Reflect.apply(fn,self,args);
      check(value,undefined);
      return value;
    });
  }
  return result => {
    check(result,undefined);
    check(ctx.eval,originalEval);
    if (kind==="hoist") checkBinding("x",undefined,false);
    else if (kind==="direct" && !strict) checkBinding("x",undefined,true);
    else absent("x");
    if (kind==="symbol") {
      check(typeof ctx.sym,"symbol");
      checkBinding("sym",ctx.sym,false);
    } else absent("sym");
    if (instrument) {
      check(asserted,probes);
      check(calls,probes);
      check(constructed,kind==="construct" ? creation.length : 0);
      check(valueOf,kind==="symbol" ? 1 : 0);
      check(symbols,kind==="symbol" || numeric ? 1 : 0);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false,mode);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true,mode));
  };
}

export const scalarArgument = makeObserver(cases,monitor);
