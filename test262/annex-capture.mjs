import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings, sameChecks } from "./try-flow.mjs";
import { ordinary } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/language/function-code/block-decl-func-block-scoping.js",{"sha256":"19d7713b693780189c70c14df23117cf9d13416e45cc42209d80626e4ddfa6ed","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-block-scoping.js",{"sha256":"9043812c994597216f10f5f99fa274da5cf81e3ed0a197d6bc6b0fddb6a723f9","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-block-scoping.js",{"sha256":"e8d3e3dc7ca38adf31e31d7d56428e6b05d532682d200f0e4cd016eea9a7ea30","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-block-scoping.js",{"sha256":"8429fc469bb12961df61123e917ee45dd44ede3dbbf56085eb2a223122e23d22","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/if-decl-no-else-func-block-scoping.js",{"sha256":"ee1e1c89442d770fbf8756f051ef6aacb9af9db8c60914c264cfee8ec3ed1327","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-block-scoping.js",{"sha256":"ed0693e946530c773098e912f700bcf755611018adad74291b0771a47002a170","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/switch-case-func-block-scoping.js",{"sha256":"b715ebda4ab3dfd082afe013803a7e3137e92e57a1f0996cd024cacb3affd041","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/function-code/switch-dflt-func-block-scoping.js",{"sha256":"eb015ec29a0ca3edde1638fc4cbb4b94ccb7e050bad60074b399d3bcc84c393e","profile":"annexCapture","kind":"wrapper","probes":3}],
  ["test/annexB/language/global-code/block-decl-global-block-scoping.js",{"sha256":"cd0a11fd7c2b2b6f21419324e71a306a1dbd4da842f39d641e641f2262e5df04","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-block-scoping.js",{"sha256":"e07d0ae0dbe1c66b591366eb3d9b9e25087774ac3c79581578f829cbedcd0000","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-block-scoping.js",{"sha256":"900ebe4bb2d8b9b8a29679546567deae018c139742790bb214cff0da953f993a","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-block-scoping.js",{"sha256":"f558d4f6702bec07bd9bf303e0c1caeaacf55b50ff8b4e0161065ed682c163b6","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/if-decl-no-else-global-block-scoping.js",{"sha256":"90a5ccfc22733a90f102d1c52aca956ae7b915a98fc037937eca04e98ddf0aba","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-block-scoping.js",{"sha256":"1decf443eebf6f0c3f917ebcc9758ada591dc4b684057f2dda7f0325387dfeb7","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/switch-case-global-block-scoping.js",{"sha256":"88579e1a3dd814ad1d6ee4e24252ffe539d8f3a8f838b5f8410539b8af12463a","profile":"annexCapture","kind":"global","probes":3}],
  ["test/annexB/language/global-code/switch-dflt-global-block-scoping.js",{"sha256":"4ed5238981ab5179ef105e13414c9707cc6b5fbb91ed7c876ba5373b1af0f2c9","profile":"annexCapture","kind":"global","probes":3}],
]);

const profiles = new Map([["annexCapture",{flags:["generated","noStrict"],modes:["sloppy"]}]]);
const gate = pinned(cases,profiles);
export const { verifyEval, requireSource } = gate;

function checkProbes(ctx,path,spec) {
  const expected = [
    ["decl","decl","Block-scoped binding value is function object at execution time"],
    [123,123,"Block-scoped binding is mutable"],
    ["decl","decl","Block-scoped binding is independent of outer var-scoped binding"]
  ];
  assert.equal(expected.length,spec.probes,path);
  return sameChecks(ctx,path,expected);
}

// Diagnostic replay with accessor slots in a second pristine realm. In
// particular the second call obtains its target before overwriting that slot.
function events(ctx,row,spec) {
  const {path} = row;
  const caller = spec.kind === "wrapper";
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const complete = checkProbes(ctx,path,spec);
  const writes = [
    ...(caller ? ["set varBinding"] : []),
    "set initialBV","set currentBV","get initialBV",
    "set initialBV","set currentBV","get currentBV",
    ...(caller ? ["get varBinding"] : []),
    "set initialBV","set currentBV"
  ];
  let seen = 0, saved;
  const values = new Map();
  for (const name of ["initialBV","currentBV",...(caller ? ["varBinding"] : [])]) {
    assert.equal(name in ctx,false,path);
    Object.defineProperty(ctx,name,{
      enumerable:true,configurable:false,
      get() {
        assert.equal(writes[seen++],"get "+name,path);
        const value = values.get(name);
        assert.equal(value,name === "currentBV" ? 123 : saved,path);
        return value;
      },
      set(value) {
        assert.equal(writes[seen++],"set "+name,path);
        if (name === "varBinding" || (name === "initialBV" && !values.has(name))) {
          if (saved === undefined) {
            saved = value;
            ordinary(path,saved,fnProto,objProto);
          }
          assert.equal(value,saved,path);
        } else assert.equal(value,123,path);
        values.set(name,value);
      }
    });
  }
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(seen,writes.length,path);
    assert.equal(values.get("initialBV"),123,path);
    assert.equal(values.get("currentBV"),123,path);
    assert.equal(caller ? values.get("varBinding") : ctx.f,saved,path);
  };
}

export const annexCapture = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  const names = ["f","_f","initialBV","currentBV","varBinding"];
  for (const x of names) assert.equal(x in ctx,false,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const complete = checkProbes(ctx,path,spec);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    const caller = spec.kind === "wrapper";
    const name = caller ? "varBinding" : "f";
    ordinary(path,ctx[name],fnProto,objProto);
    const expected = new Map([["initialBV",123],["currentBV",123],[name,ctx[name]]]);
    if (!caller && path.includes("/if-decl-else-decl-")) expected.set("_f",undefined);
    bindings(ctx,path,names,expected);
    gate.trace(row,mode,spec,source,fresh => events(fresh,row,spec));
  };
});
