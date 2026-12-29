import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/slice/species-constructor-is-not-object.js",{"sha256":"4a223425be2209802718f8cac7707f59a92e7a95187d01a09b0054b6e535d9e0","profile":"bufferSpecies","shared":false,"kind":"constructor-is-not-object","probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-constructor-is-undefined.js",{"sha256":"ac9b76b027a5f394834713cfd13b98f8c3eef3725197d126c48a83b8aff60c6d","profile":"bufferSpecies","shared":false,"kind":"constructor-is-undefined","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-is-not-constructor.js",{"sha256":"a57eef96d67d536317ae04701842e9c26b960f57eb9c247e5697abbebe441a7b","profile":"bufferSpecies","shared":false,"kind":"is-not-constructor","probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-is-not-object.js",{"sha256":"6c9962b7634a6dd2145d502ed24d21cea6318c84122baa89a690d9899cc8899a","profile":"bufferSpecies","shared":false,"kind":"is-not-object","probes":4}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-is-null.js",{"sha256":"8421f122ced1e764e3994ab708553e4be952777202e163a78f702803b8963a1a","profile":"bufferSpecies","shared":false,"kind":"is-null","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-is-undefined.js",{"sha256":"e821f050ba73a3e56c6c95d4dacded72f8614c835b88eb81fe51ca9ea0a6fe09","profile":"bufferSpecies","shared":false,"kind":"is-undefined","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-returns-larger-arraybuffer.js",{"sha256":"05807660c83e00fc3e39311ed76dccb66f05d1e9b0cff3b5659d48e0b1c742ff","profile":"bufferSpecies","shared":false,"kind":"returns-larger-arraybuffer","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-returns-not-arraybuffer.js",{"sha256":"c42c6c3c01a8d1bbdcf34aa3d5c0766cea8e893c7369b378d550b3f60959d20e","profile":"bufferSpecies","shared":false,"kind":"returns-not-arraybuffer","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-returns-same-arraybuffer.js",{"sha256":"4941b05d197119583a6dfc912f15e54882946ea6692b9603330a1f8d18072fb7","profile":"bufferSpecies","shared":false,"kind":"returns-same-arraybuffer","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species-returns-smaller-arraybuffer.js",{"sha256":"9a33c6ea5ce40a039acbb645e47220a5481f8794e9202d1a979500fc26bbd4b5","profile":"bufferSpecies","shared":false,"kind":"returns-smaller-arraybuffer","probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/slice/species.js",{"sha256":"795f63611042e2fd0dbfb410567f9a9042794f66a41d8aa8e2b22d8d4bf56642","profile":"bufferSpecies","shared":false,"kind":"species","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-constructor-is-not-object.js",{"sha256":"28967e15d1f3412076cd1632bbb1ec1ad49f6d1fed06c18fc5db156fae2bc19e","profile":"bufferSpecies","shared":true,"kind":"constructor-is-not-object","probes":5}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-constructor-is-undefined.js",{"sha256":"fd08a877c8961d68a290a89158a56e17b96367b9a5b59b88c7acc3f5b2900515","profile":"bufferSpecies","shared":true,"kind":"constructor-is-undefined","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-is-not-constructor.js",{"sha256":"b267bfc52f36090dc4a2bb64faff04819f140a128f444b57c6cc516c5aee0085","profile":"bufferSpecies","shared":true,"kind":"is-not-constructor","probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-is-not-object.js",{"sha256":"b37e79d383465d9888eb49ec9f809f10cc843be65760796f115e531be45c9f7d","profile":"bufferSpecies","shared":true,"kind":"is-not-object","probes":4}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-is-null.js",{"sha256":"c917c462fa921cac4101952def8e0b1c07808e879335d41ee862b37daffb62de","profile":"bufferSpecies","shared":true,"kind":"is-null","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-is-undefined.js",{"sha256":"74ab4e06edfcefaef5507470cd3f9c64e33061a4219027c6d6a7064566414b89","profile":"bufferSpecies","shared":true,"kind":"is-undefined","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-returns-larger-arraybuffer.js",{"sha256":"95e42bc35eafeb48911248ade4429afc0ff4c4146dd91c0cdbd90ed5b4d2da08","profile":"bufferSpecies","shared":true,"kind":"returns-larger-arraybuffer","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-returns-not-arraybuffer.js",{"sha256":"2729b78191e596e4a9088f5a2f065d4f4fa9a31cba19ca2dfe93e9cbe588e205","profile":"bufferSpecies","shared":true,"kind":"returns-not-arraybuffer","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-returns-same-arraybuffer.js",{"sha256":"2769b9ae6813b8916d9031b638d1a260cb1d03622d111281b8d8a556ed3b269c","profile":"bufferSpecies","shared":true,"kind":"returns-same-arraybuffer","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species-returns-smaller-arraybuffer.js",{"sha256":"4bb49b83ecd9d49e3e722b0852fbe964addff363f5e3877a1158081a00f552f8","profile":"bufferSpecies","shared":true,"kind":"returns-smaller-arraybuffer","probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/slice/species.js",{"sha256":"e1532b670b550d549e6881ebccff8b35719f0dc202327e2a4e9204606b102b12","profile":"bufferSpecies","shared":true,"kind":"species","probes":1}],
]);

const profiles = new Map([["bufferSpecies",{modes:["sloppy","strict"],flags:[]}]]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);


function values(kind) {
  switch (kind) {
    case "constructor-is-not-object": return ["null","Boolean","String","Symbol","Number"];
    case "is-not-object": return ["Boolean","String","Symbol","Number"];
    case "is-not-constructor": return ["Object","Function.prototype"];
    default: return null;
  }
}

function family(ctx,spec) {
  return spec.shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
}

function block(ctx,path,spec,obj,n) {
  const proto = family(ctx,spec).prototype;
  assert.equal(Object.getPrototypeOf(obj),proto,path);
  const read = Object.getOwnPropertyDescriptor(proto,"byteLength").get;
  assert.equal(Reflect.apply(read,obj,[]),n,path);
  assert.equal(obj[spec.shared ? "growable" : "resizable"],false,path);
  for (const b of new ctx.Uint8Array(obj)) assert.equal(b,0,path);
}

function value(ctx,path,label,x) {
  switch (label) {
    case "null": return assert.equal(x,null,path);
    case "Boolean": return assert.equal(x,true,path);
    case "String": return assert.equal(x,"",path);
    case "Number": return assert.equal(x,1,path);
    case "Symbol": return assert.equal(typeof x,"symbol",path);
    case "Function.prototype": return assert.equal(x,ctx.Function.prototype,path);
    case "Object":
      assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
      return assert.equal(Reflect.ownKeys(x).length,0,path);
    default: assert.fail(path);
  }
}

const rejected = kind => Boolean(values(kind)) || [
  "returns-not-arraybuffer","returns-same-arraybuffer","returns-smaller-arraybuffer"
].includes(kind);

// Independent realm only. Capture the selected override, all construction
// arguments and the object returned by the body before the postcondition check.
function auxiliary(ctx,path,spec) {
  const proto = family(ctx,spec).prototype;
  const key = ctx.Symbol.species;
  const kind = spec.kind;
  const events = [];
  const custom = kind.startsWith("returns-") || kind === "species";
  proto.slice = new Proxy(proto.slice,{
    apply(fn,self,args) {
      const ctor = self.constructor;
      const e = {self,args:[...args],ctor,chosen:ctor?.[key],built:[]};
      events.push(e);
      try {
        if (custom) {
          ctor[key] = new Proxy(e.chosen,{
            construct(body,argv,newTarget) {
              const obj = Reflect.construct(body,argv,newTarget);
              e.built.push({args:[...argv],obj});
              return obj;
            }
          });
        }
        e.result = Reflect.apply(fn,self,args);
        return e.result;
      } catch (err) {
        e.error = err;
        throw err;
      } finally {
        if (custom) ctor[key] = e.chosen;
      }
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(events.length,spec.probes,path);
    block(ctx,path,spec,ctx.arrayBuffer,8);
    for (const [i,e] of events.entries()) {
      assert.equal(e.self,ctx.arrayBuffer,path);
      assert.equal(e.args.length,0,path);
      const direct = kind.startsWith("constructor-");
      if (!direct) assert.equal(e.ctor,ctx.speciesConstructor,path);
      const labels = values(kind);
      if (labels) value(ctx,path,labels[i],direct ? e.ctor : e.chosen);
      else if (!custom) assert.equal(direct ? e.ctor : e.chosen,
        kind === "is-null" ? null : undefined,path);
      assert.equal(e.built.length,custom ? 1 : 0,path);
      if (custom) {
        const [{args,obj}] = e.built;
        assert.deepEqual(args,[8],path);
        if (kind === "returns-not-arraybuffer") value(ctx,path,"Object",obj);
        else if (kind === "returns-same-arraybuffer") assert.equal(obj,e.self,path);
        else {
          block(ctx,path,spec,obj,kind === "returns-larger-arraybuffer" ? 10 :
            kind === "returns-smaller-arraybuffer" ? 4 : 8);
          assert.notEqual(obj,e.self,path);
          if (!rejected(kind)) assert.equal(obj,e.result,path);
        }
      }
      if (rejected(kind)) {
        assert.equal(Object.getPrototypeOf(e.error),ctx.TypeError.prototype,path);
        assert.equal(Object.hasOwn(e,"result"),false,path);
      } else {
        assert.equal(Object.hasOwn(e,"error"),false,path);
        assert.equal(e.result,ctx.result,path);
        assert.notEqual(e.self,e.result,path);
        // Post-run probe only. Confirm disjoint mutable backing storage.
        new ctx.Uint8Array(e.result)[0] = 55;
        assert.equal(new ctx.Uint8Array(e.self)[0],0,path);
      }
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const {kind} = spec;
  for (const name of ["arrayBuffer","result","resultBuffer","speciesConstructor","callSlice"])
    assert.equal(name in ctx,false,path);
  const checks = literalProbes(ctx,path);
  return output => {
    assert.equal(output,undefined,path);
    block(ctx,path,spec,ctx.arrayBuffer,8);
    const labels = values(kind);
    if (labels) {
      const subject = kind.startsWith("constructor-") ? "constructor" : "constructor[Symbol.species]";
      for (const label of labels) checks.throws(ctx.TypeError,"\x60"+subject+"\x60 value is "+label);
    } else if (rejected(kind)) checks.throws(ctx.TypeError);
    else {
      block(ctx,path,spec,ctx.result,kind === "returns-larger-arraybuffer" ? 10 : 8);
      assert.notEqual(ctx.result,ctx.arrayBuffer,path);
      if (kind === "returns-larger-arraybuffer") checks.same(10);
      else if (kind === "species") {
        assert.equal(ctx.result,ctx.resultBuffer,path);
        checks.same(ctx.result);
      } else checks.same(family(ctx,spec).prototype);

    }
    checks.finish(spec.probes);
    trace(row,mode,spec,source,fresh => auxiliary(fresh,path,spec));
  };
}

export const bufferSpecies = makeObserver(cases,monitor);
