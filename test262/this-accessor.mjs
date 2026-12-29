import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/function-code/10.4.3-1-103.js",{"sha256":"cb7ed5d85080b023c8d02ded38ec86383c5a0bcf116975ee2a56aa8451e4034c","profile":"thisAccessor","kind":103,"probes":2}],
  ["test/language/function-code/10.4.3-1-104.js",{"sha256":"b3011040a25b30bca0b2f21bf39460a6ee9c1a3b7c617f2c5407f7cf72793e78","profile":"thisAccessorStrict","kind":104,"probes":1}],
  ["test/language/function-code/10.4.3-1-105.js",{"sha256":"28afdb003e1d2e350696ad75714a9e21ae02df20ffc55378f724ce3cbd7e151e","profile":"thisAccessorSloppy","kind":105,"probes":2}],
  ["test/language/function-code/10.4.3-1-106.js",{"sha256":"89151284407fe3e8c8973ab4de133e9eadce804f8860a7b40b820e1ea64fe9cd","profile":"thisAccessorStrict","kind":106,"probes":1}],
  ["test/language/function-code/10.4.3-1-54-s.js",{"sha256":"b4c05403c074e0fd39c16193115ea140ea98b671e526b796e08288b56a7440a6","profile":"thisAccessor","kind":54,"probes":1}],
  ["test/language/function-code/10.4.3-1-54gs.js",{"sha256":"94c6f81749764fc0b9a44d546e0ab755e320ca016574aaf9d7369b9a35e6d84b","profile":"thisAccessorSloppy","kind":54,"probes":0}],
  ["test/language/function-code/10.4.3-1-55-s.js",{"sha256":"6e3e7255ad4f4edc7b25992c663cb1e83f84772a51f49de12ffa805ab94ea2ff","profile":"thisAccessor","kind":55,"probes":1}],
  ["test/language/function-code/10.4.3-1-55gs.js",{"sha256":"81fff87d482f022181264a7dc6519c6d679813f2a2901c9a7e6b53ffd5f18116","profile":"thisAccessor","kind":55,"probes":0}],
  ["test/language/function-code/10.4.3-1-56-s.js",{"sha256":"c2cb4934e3a1a803208a27e1930f043eb95c27e240d8ccef13fff63d07d97469","profile":"thisAccessor","kind":56,"probes":1}],
  ["test/language/function-code/10.4.3-1-56gs.js",{"sha256":"bfcfdb56bd3969e4b1c11a79891083673c6598e9d9d556f3aa7ceb6f866e480a","profile":"thisAccessor","kind":56,"probes":0}],
  ["test/language/function-code/10.4.3-1-57-s.js",{"sha256":"1022cf1e7a53e87b97ba3b4c94015ac8121221256b6df81f9b4b4f958094c0e0","profile":"thisAccessor","kind":57,"probes":1}],
  ["test/language/function-code/10.4.3-1-57gs.js",{"sha256":"d9822d46aa25cb69745a4d93a2423da776ca989ca99524df9ad0e86f5ca2c270","profile":"thisAccessor","kind":57,"probes":0}],
  ["test/language/function-code/10.4.3-1-58-s.js",{"sha256":"d00499436704bde6a56ffdf0588ef81eb9878c233a6333a8afc645af538aad01","profile":"thisAccessor","kind":58,"probes":1}],
  ["test/language/function-code/10.4.3-1-58gs.js",{"sha256":"b903b06981dfe2130b74b21da938ea8f51b9230b0dde2c7ce12c2f0cfe5fd876","profile":"thisAccessor","kind":58,"probes":0}],
  ["test/language/function-code/10.4.3-1-59-s.js",{"sha256":"6f6ca560df45a68788cdabab50b0f2512627fad166db969382b42f5200ad3511","profile":"thisAccessor","kind":59,"probes":1}],
  ["test/language/function-code/10.4.3-1-59gs.js",{"sha256":"5793fa5ac9edce20dc0b2db78a9d6c8aa367795c1d657870593207be7c9bbfe3","profile":"thisAccessor","kind":59,"probes":0}],
  ["test/language/function-code/10.4.3-1-60-s.js",{"sha256":"fe2ea6e9198b98f8dc37b0aadbe518c157d685d4ff03484297c6bd789621b7e0","profile":"thisAccessor","kind":60,"probes":1}],
  ["test/language/function-code/10.4.3-1-60gs.js",{"sha256":"db8706dea0285d34c287ee7b0a88224f2b916c1545b12c5a5d0214142a7d4927","profile":"thisAccessor","kind":60,"probes":0}],
  ["test/language/function-code/10.4.3-1-61-s.js",{"sha256":"6fd7001a1d463dc50da9983dcc932c6dff86a824d4624aa00d0d23556f282bd6","profile":"thisAccessor","kind":61,"probes":1}],
  ["test/language/function-code/10.4.3-1-61gs.js",{"sha256":"05dde0f99fb1d8f97232e53eb5feccb0814898cd76c180a4d721dbddc6595eec","profile":"thisAccessor","kind":61,"probes":0}],
]);

const profiles = new Map([
  ["thisAccessor",{flags:[],modes:["sloppy","strict"]}],
  ["thisAccessorSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["thisAccessorStrict",{flags:["onlyStrict"],modes:["strict"]}]
]);
export const {verifyEval,requireSource,trace} = pinned(cases,profiles);

const write = n => [56,57,60,61].includes(n);
const numeric = n => n >= 103;

function verifyDescriptor(path,owner,n,proto) {
  const asLiteral = n < 58;
  const which = write(n) ? "set" : "get";
  const d = Object.getOwnPropertyDescriptor(owner,numeric(n) ? "x" : "foo");
  assert.ok(d && !Object.hasOwn(d,"value"),path);
  assert.equal(d.enumerable,asLiteral,path);
  assert.equal(d.configurable,asLiteral,path);
  assert.equal(d[which === "get" ? "set" : "get"],undefined,path);
  const fn = d[which];
  assert.equal(typeof fn,"function",path);
  assert.equal(Object.getPrototypeOf(fn),proto,path);
  expectData(path,fn,"length",write(n) ? 1 : 0,false,false,true);
  expectData(path,fn,"name",asLiteral ? which+" foo" : which,false,false,true);
  assert.equal(Object.hasOwn(fn,"prototype"),!asLiteral,path);
}

// A second authenticated context observes the unmodified source's
// defineProperty calls and delegates each accessor to the original function.
function traceMethod(ctx,path,n,mode) {
  const proto = ctx.Object.prototype;
  const numberProto = ctx.Number.prototype;
  const unbox = numberProto.valueOf;
  const method = ctx.Object.defineProperty;
  const which = write(n) ? "set" : "get";
  let definitions = 0;
  const observed = [];
  ctx.Object.defineProperty = new Proxy(method,{
    apply(target,receiver,args) {
      assert.equal(receiver,ctx.Object,path);
      assert.equal(definitions++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],numeric(n) ? proto : ctx.o,path);
      assert.equal(args[1],numeric(n) ? "x" : "foo",path);
      const record = args[2];
      assert.equal(Reflect.ownKeys(record).length,1,path);
      assert.equal(typeof record[which],"function",path);
      record[which] = new Proxy(record[which],{
        apply(fn,self,actual) {
          assert.equal(actual.length,write(n) ? 1 : 0,path);
          assert.equal(self,numeric(n) ? 5 : ctx.o,path);
          if (write(n)) {
            assert.equal(actual[0],3,path);
            assert.equal(ctx.x,2,path);
          }
          const result = Reflect.apply(fn,self,actual);
          if (numeric(n)) {
            if (mode === "strict") assert.equal(result,5,path);
            else {
              assert.equal(typeof result,"object",path);
              assert.equal(Object.getPrototypeOf(result),numberProto,path);
              assert.equal(Reflect.apply(unbox,result,[]),5,path);
              assert.ok(!observed.includes(result),path);
            }
          } else if (write(n)) {
            assert.equal(result,undefined,path);
            assert.equal(ctx.x,ctx.o,path);
          } else assert.equal(result,self,path);
          observed.push(result);
          return result;
        }
      });
      const out = Reflect.apply(target,receiver,args);
      assert.equal(out,args[0],path);
      return out;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(definitions,1,path);
    assert.equal(observed.length,n === 103 || n === 105 ? 2 : 1,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const n = spec.kind;
  const fn = ctx.Function.prototype, base = ctx.Object.prototype;
  const define = ctx.Object.defineProperty;
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  assert.equal("x" in ctx,false,path);
  assert.equal("o" in ctx,false,path);
  assert.equal(Object.hasOwn(base,"x"),false,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(ctx.Object.defineProperty,define,path);
    const owner = numeric(n) ? base : ctx.o;
    verifyDescriptor(path,owner,n,fn);
    if (numeric(n)) {
      assert.equal(Object.hasOwn(ctx,"x"),false,path);
      assert.equal(Object.hasOwn(ctx,"o"),false,path);
      switch (n) {
        case 103:
          probes.same(false,"(5).x == 0");
          probes.truth("(5).x == 5");
          break;
        case 104:
          probes.truth("(5).x === 5");
          break;
        case 105:
          probes.same(false,"(5).x === 5");
          probes.same("object","typeof (5).x");
          break;
        case 106:
          probes.same("number","typeof (5).x");
          break;
        default: assert.fail(path);
      }
    } else {
      assert.equal(Object.getPrototypeOf(owner),base,path);
      assert.equal(Reflect.ownKeys(owner).length,1,path);
      expectData(path,ctx,"o",owner,true,true,false);
      if (write(n)) expectData(path,ctx,"x",owner,true,true,false);
      else assert.equal("x" in ctx,false,path);
      if (spec.probes) probes.same(owner,write(n) ? "x" : "o.foo");
    }
    probes.finish(spec.probes);
    if (n >= 58) trace(row,mode,spec,source,fresh => traceMethod(fresh,path,n,mode));
  };
}

export const thisAccessor = makeObserver(select(cases,"thisAccessor"),monitor);
export const thisAccessorStrict = makeObserver(select(cases,"thisAccessorStrict"),monitor);
export const thisAccessorSloppy = makeObserver(select(cases,"thisAccessorSloppy"),monitor);
