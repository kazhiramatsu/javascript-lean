import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { factoryRoster } from "./typed-callback.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/isView/arg-has-no-viewedarraybuffer.js",{"sha256":"69fd701058d4d7e1f5c98d55ad34287f5f258f5b6de4a63b30aa76f10dc17dfe","kind":"arg-has-no-viewedarraybuffer","profile":"bufferView","probes":2}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-arraybuffer.js",{"sha256":"8670131b68460b3f0510ecb2aaca91627e98890f4e2870f85cc273c3115d61bd","kind":"arraybuffer","profile":"bufferView","probes":1}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-dataview-buffer.js",{"sha256":"e1962aa2887f0bc7201d716f71fa6ca45db1234065bdc402382bba4c1de1b900","kind":"dataview-buffer","profile":"bufferView","probes":1}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-dataview-constructor.js",{"sha256":"28eaf09cf5a028792a6d86b94efca9dc019640956a3c0c18dbffe5112683332a","kind":"dataview-constructor","profile":"bufferView","probes":1}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-dataview-subclass-instance.js",{"sha256":"ae677fa63dfe206d04fb838b81ebaaefa165b4d769723c3081bbdfd54c897397","kind":"dataview-subclass-instance","profile":"bufferView","probes":1}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-dataview.js",{"sha256":"33ce7bc305f0a1319dd77886a8e729a1b5b43a42244c799847fc8e9639cc35aa","kind":"dataview","profile":"bufferView","probes":1}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-not-object.js",{"sha256":"e2b33453eab366a60aa65d45726d535ab417d0c4f30ee9827bd9d494792a2cc1","kind":"not-object","profile":"bufferView","probes":4}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-typedarray-buffer.js",{"sha256":"bc23892f34dc632cec410e5e462276c83fbc30d43d11959eaa31b2fc544cbae1","kind":"typedarray-buffer","profile":"bufferViewTyped","probes":96}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-typedarray-constructor.js",{"sha256":"1a7ad9b7dc333fd2b035e8fec02babdd7f067ae4c3ec555fd7ea4076e0c88c21","kind":"typedarray-constructor","profile":"bufferViewTyped","probes":12}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-typedarray-subclass-instance.js",{"sha256":"72d018340a49127dedbe4a5853386aa554d72da435c796bccbcf67fb1a7d5a2a","kind":"typedarray-subclass-instance","profile":"bufferViewTyped","probes":96}],
  ["test/built-ins/ArrayBuffer/isView/arg-is-typedarray.js",{"sha256":"373d10ec3927b69680d1b3806d7544076e222bf91431c9aaaf4735254bccb240","kind":"typedarray","profile":"bufferViewTyped","probes":96}],
  ["test/built-ins/ArrayBuffer/isView/invoked-as-a-fn.js",{"sha256":"82551de8e814159e3f66b0f163ac58abfba4ddd7247eb71f20a47a5c2a3a6e5f","kind":"invoked-as-a-fn","profile":"bufferViewTyped","probes":99}],
  ["test/built-ins/ArrayBuffer/isView/no-arg.js",{"sha256":"f84370e106b665f91e230d295a87792714c638fd6a664f1d171fc49c3f577bc9","kind":"no-arg","profile":"bufferView","probes":1}],
]);

const core = "bufferView", typed = core+"Typed";
const guards = new Map([core,typed].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === typed) {
    includes.push("testTypedArray.js");
    helpers.set("testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function modes(ctx,path,spec) {
  if (spec.profile !== typed) return [];
  const direct = spec.kind === "typedarray-constructor";
  factoryRoster(ctx,false,direct);
  factoryRoster(ctx,true,direct);
  const ctors = [...ctx.typedArrayConstructors,...ctx.bigIntArrayConstructors];
  const factories = direct ? [ctx.makePassthrough] : [...ctx.typedArrayCtorArgFactories];
  assert.deepEqual([...ctx.allTypedArrayConstructors],ctors,path);
  assert.equal(ctors.length,12,path);
  assert.equal(factories.length,direct ? 1 : 8,path);
  return factories.flatMap(f => ctors.map(C => ({C,name:"bound "+f.name})));
}

function mainChecks(checks,path,spec) {
  switch (spec.kind) {
    case "arg-has-no-viewedarraybuffer": checks.same(false,"ordinary object"); checks.same(false,"Array"); break;
    case "arraybuffer": case "dataview-buffer": case "no-arg": checks.same(false); break;
    case "not-object":
      for (const label of ["null","undefined","number","string"]) checks.same(false,label);
      break;
    case "dataview-constructor": checks.same(false,"DataView"); break;
    case "dataview": checks.same(true); break;
    case "dataview-subclass-instance": checks.truth(); break;
    case "typedarray-buffer": case "typedarray-constructor":
      for (let i=0;i<spec.probes;i++) checks.same(false);
      break;
    case "typedarray": for (let i=0;i<96;i++) checks.same(true); break;
    case "typedarray-subclass-instance": for (let i=0;i<96;i++) checks.truth(); break;
    case "invoked-as-a-fn":
      for (let i=0;i<96;i++) checks.same(true,"instance of TypedArray");
      checks.same(true,"instance of DataView");
      checks.same(false,"undefined arg");
      checks.same(false,"ordinary object");
      break;
    default: assert.fail(path);
  }
  checks.finish(spec.probes);
}

function typedCalls(ctx,path,spec,list,events) {
  const direct = spec.kind === "typedarray-constructor";
  let loops=0,visits=0;
  const seen = new Set();
  const buffer = Object.getOwnPropertyDescriptor(ctx.TypedArray.prototype,"buffer").get;
  ctx.testWithAllTypedArrayConstructors = new Proxy(ctx.testWithAllTypedArrayConstructors,{
    apply(helper,self,args) {
      assert.equal(++loops,1,path);
      assert.equal(args.length,direct ? 3 : 1,path);
      if (direct) {
        assert.equal(args[1],null,path);
        assert.deepEqual([...args[2]],["passthrough"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(callback,that,params) {
          const {C,name} = list[visits];
          const pos = visits++;
          assert.equal(params.length,2,path);
          assert.equal(params[0],C,path);
          assert.equal(params[1].name,name,path);
          assert.equal(events.length,pos,path);
          let made=0,built=0,arg,view;
          params[1] = new Proxy(params[1],{
            apply(factory,bound,argv) {
              assert.equal(++made,1,path);
              assert.deepEqual([...argv],[0],path);
              arg = Reflect.apply(factory,bound,argv);
              return arg;
            }
          });
          if (!direct) params[0] = new Proxy(C,{
            construct(fn,argv,target) {
              assert.equal(++built,1,path);
              assert.equal(made,1,path);
              assert.equal(argv.length,1,path);
              assert.equal(argv[0],arg,path);
              view = Reflect.construct(fn,argv,target);
              assert.equal(Object.getPrototypeOf(view),target.prototype,path);
              if (spec.kind === "typedarray-subclass-instance") {
                assert.notEqual(target,params[0],path);
                assert.equal(Object.getPrototypeOf(target),params[0],path);
                assert.equal(Object.getPrototypeOf(target.prototype),C.prototype,path);
              } else assert.equal(target,params[0],path);
              return view;
            }
          });
          const value = Reflect.apply(callback,that,params);
          assert.equal(value,undefined,path);
          assert.equal(events.length,pos+1,path);
          assert.equal(made,direct ? 0 : 1,path);
          assert.equal(built,direct ? 0 : 1,path);
          const e = events[pos];
          assert.equal(e.args.length,1,path);
          if (direct) {
            assert.equal(e.args[0],C,path);
            assert.equal(e.answer,false,path);
          } else {
            assert.equal(view.length,0,path);
            assert.equal(view.byteOffset,0,path);
            const backing = Reflect.apply(buffer,view,[]);
            assert.equal(backing.byteLength,0,path);
            assert.equal(seen.has(view) || seen.has(backing),false,path);
            seen.add(view); seen.add(backing);
            const rab = ["bound makeResizableArrayBuffer","bound makeGrownArrayBuffer",
              "bound makeShrunkArrayBuffer"].includes(name);
            assert.equal(backing.resizable,rab,path);
            if (rab || name === "bound makeArrayBuffer") assert.equal(backing,arg,path);
            const returnBuffer = spec.kind === "typedarray-buffer";
            assert.equal(e.args[0],returnBuffer ? backing : view,path);
            assert.equal(e.answer,!returnBuffer,path);
          }
          return value;
        }
      });
      return Reflect.apply(helper,self,args);
    }
  });
  return () => {
    assert.equal(loops,1,path);
    assert.equal(visits,list.length,path);
  };
}

function checkData(ctx,path,kind,event,sample) {
  assert.equal(event.args.length,1,path);
  assert.equal(event.args[0],sample,path);
  if (kind === "dataview-buffer" || kind === "arraybuffer") {
    assert.equal(Object.getPrototypeOf(sample),ctx.ArrayBuffer.prototype,path);
    assert.equal(sample.byteLength,1,path);
    assert.equal(event.answer,false,path);
  } else {
    const proto = Object.getPrototypeOf(sample);
    if (kind === "dataview-subclass-instance") {
      assert.notEqual(proto,ctx.DataView.prototype,path);
      assert.equal(Object.getPrototypeOf(proto),ctx.DataView.prototype,path);
      assert.equal(Object.getPrototypeOf(proto.constructor),ctx.DataView,path);
    } else assert.equal(proto,ctx.DataView.prototype,path);
    assert.equal(sample.byteOffset,0,path);
    assert.equal(sample.byteLength,0,path);
    assert.equal(sample.buffer.byteLength,1,path);
    assert.equal(event.answer,true,path);
  }
}

function auxiliary(ctx,path,spec) {
  const events = [];
  const list = modes(ctx,path,spec);
  const finish = list.length ? typedCalls(ctx,path,spec,list,events) : () => {};
  const key = spec.kind;
  const alias = key === "invoked-as-a-fn";
  let extracted;
  if (key === "dataview-buffer") {
    const proto = ctx.DataView.prototype;
    const desc = Object.getOwnPropertyDescriptor(proto,"buffer");
    Object.defineProperty(proto,"buffer",{...desc,get:new Proxy(desc.get,{
      apply(fn,self,args) {
        assert.equal(extracted,undefined,path);
        assert.equal(args.length,0,path);
        assert.equal(Object.getPrototypeOf(self),proto,path);
        assert.equal(self.byteLength,0,path);
        assert.equal(self.byteOffset,0,path);
        extracted = Reflect.apply(fn,self,args);
        return extracted;
      }
    })});
  }
  ctx.ArrayBuffer.isView = new Proxy(ctx.ArrayBuffer.isView,{
    apply(fn,self,args) {
      const answer = Reflect.apply(fn,self,args);
      events.push({self,args:[...args],answer});
      return answer;
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    finish();
    assert.equal(events.length,spec.probes,path);
    for (const hit of events) assert.equal(hit.self,alias ? undefined : ctx.ArrayBuffer,path);
    if (alias) {
      assert.equal(ctx.isView,ctx.ArrayBuffer.isView,path);
      checkData(ctx,path,key,events[96],ctx.dv);
      assert.equal(events[97].args.length,0,path);
      assert.equal(events[97].answer,false,path);
      assert.equal(events[98].args.length,1,path);
      assert.equal(Object.getPrototypeOf(events[98].args[0]),ctx.Object.prototype,path);
      assert.equal(events[98].answer,false,path);
      return;
    }
    if (list.length) return;
    const [e] = events;
    switch (key) {
      case "arg-has-no-viewedarraybuffer":
        for (const [i,proto] of [ctx.Object.prototype,ctx.Array.prototype].entries()) {
          assert.equal(events[i].args.length,1,path);
          assert.equal(Object.getPrototypeOf(events[i].args[0]),proto,path);
          assert.equal(events[i].answer,false,path);
        }
        break;
      case "not-object":
        for (const [i,x] of [null,undefined,1,""].entries()) {
          assert.deepEqual(events[i].args,[x],path);
          assert.equal(events[i].answer,false,path);
        }
        break;
      case "dataview-constructor":
        assert.equal(e.args.length,1,path);
        assert.equal(e.args[0],ctx.DataView,path);
        assert.equal(e.answer,false,path);
        break;
      case "no-arg":
        assert.equal(e.args.length,0,path);
        assert.equal(e.answer,false,path);
        break;
      default:
        if (key === "dataview-buffer") assert.equal(ctx.sample,extracted,path);
        checkData(ctx,path,key,e,ctx.sample);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  modes(ctx,row.path,spec);
  const checks = literalProbes(ctx,row.path);
  return result => {
    assert.equal(result,undefined,row.path);
    mainChecks(checks,row.path,spec);
    guard.trace(row,mode,spec,source,other => auxiliary(other,row.path,spec));
  };
}

export const bufferView = makeObserver(select(cases,core),monitor);
export const bufferViewTyped = makeObserver(select(cases,typed),monitor);
