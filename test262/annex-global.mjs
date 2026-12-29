import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { expectData, ordinary } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/language/global-code/block-decl-global-existing-global-init.js",{"sha256":"831054512fd74b49808518c400716a33c31bc6c337b518cfeba62b04c936a5e5","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/block-decl-global-existing-non-enumerable-global-init.js",{"sha256":"c44723d7f7529def03d8a47a6bf01328b41be087abd0bc69244ef6d3e52cde5d","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/block-decl-global-init.js",{"sha256":"5b0bff2c859df7ef49bf654357e9ddd0c5b7b8b4db53b395888280744d0aaef8","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-global-init.js",{"sha256":"8680345b40ae89e3038a6805d78382d76410fea4122655a9cb075ccdcd035b30","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-existing-non-enumerable-global-init.js",{"sha256":"eece7ce851e76efa1e4be4ba2f5494071f546db90575504c2e07c73335ff9e58","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-init.js",{"sha256":"9f7b324911a68cf9a074e81ed286c1919909e651443305f2064294540bb24a69","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-global-init.js",{"sha256":"185a50a29122ff9eafd3c86f1bd7cafcd45bded3af1b2b0ed5771cf584aaf65c","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-existing-non-enumerable-global-init.js",{"sha256":"831f83ff55d13240e854c0bceec1c6170908701d59e7a0b66cef101b0a93d49b","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-init.js",{"sha256":"0b636d24808b869b6dab1243eb736758fbab3690f5d1d6c54b1dfee55906b72f","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-global-init.js",{"sha256":"87afc653b6c8e94946401bdbadef3610bdba46ca830768a8d76b2ee65b16db4f","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-existing-non-enumerable-global-init.js",{"sha256":"1251bddd1c8816b605cbe848318427285a214079e7bf770ec8f7f27a724593c8","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-init.js",{"sha256":"c6014c695216ebb379c978748f1f482b09e5aa4c439e514ab62026f13020e1f8","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-global-init.js",{"sha256":"589a98d1f0dfa820722de4eff79f36ce529479e9499979dbfdcae92b5203a375","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-no-else-global-existing-non-enumerable-global-init.js",{"sha256":"3901587528c2eefe8fead4b6142ca70087b0714e9561f6d3fdc8d78609a38a09","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/if-decl-no-else-global-init.js",{"sha256":"471ce6e2663c5ec9c1ab73ac886c9ba116318635c4c6b7753a5ab0fd3c077627","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-global-init.js",{"sha256":"94ca68322f893530ed822439014b66fcb10dc440ee056589f62c58e736da1876","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-existing-non-enumerable-global-init.js",{"sha256":"9a45c682e70e19662cf4c4abc8b4a5c22d6fb183487ad592578bf474f991373e","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-init.js",{"sha256":"fcbfedaa18159f5e8fe8e076d6531c5f3512ab019d5cbecdba6d075c3b3427fe","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/switch-case-global-existing-global-init.js",{"sha256":"45969097be1ba048e1d05d91e8e299c4cac5be51147e4f883f3519a217021c1c","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/switch-case-global-existing-non-enumerable-global-init.js",{"sha256":"6d03bfbfcc94935cc1cd262c0c6ffedc5ccfa2d8cddc176919f26d9f8246762e","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/switch-case-global-init.js",{"sha256":"d4d3e4eefd24303ff94d883ebf4e95be9ad4af9ccf04dee7b6c29b3d59183238","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-global-init.js",{"sha256":"e663dd81ba19833b980d1add172963bdd63ada158d7b06c99a3b89cde7f31255","profile":"annexGlobal","kind":"fixed","probes":3,"dynamic":true}],
  ["test/annexB/language/global-code/switch-dflt-global-existing-non-enumerable-global-init.js",{"sha256":"b15cf75ca6495a12cc28e9c983b3ba4892736322fc2dc92393f39ac34f48d1c1","profile":"annexGlobal","kind":"hidden","probes":4,"dynamic":true}],
  ["test/annexB/language/global-code/switch-dflt-global-init.js",{"sha256":"395d1c61af1bc0a6a37e55734413baaeca4c68437b819a617d9deedc3d0b0b9f","profile":"annexGlobalCompletion","kind":"fresh","probes":2,"dynamic":true}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["fnGlobalObject.js","c1cdfdd80333c70a2567377331788555c10fefc50c4cb0c573170baa8864ac1a"],
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
]);

const metadata = {
  flags:["generated","noStrict"],modes:["sloppy"],
  includes:["fnGlobalObject.js","propertyHelper.js"]
};
const profiles = new Map([["annexGlobal",metadata],["annexGlobalCompletion",metadata]]);
export const {permitsEval,verifyEval,requireSource} = pinned(cases,profiles,helpers);

const descriptorCheck = [
  "object","object","The desc argument should be an object or undefined, [object Object]"
];

// All Script arguments must be present verbatim in the authenticated
// outer source, without escapes, substitutions or line transformations.
function fragments(source,path) {
  const pattern = /\$262\.evalScript\(\x60([^\x60]*)\x60\);/g;
  const texts = [...source.matchAll(pattern)].map(m => m[1]);
  assert.equal(texts.length,3,path);
  for (const text of texts) {
    assert.match(text,/^[\x09\x0a\x20-\x7e]+$/,path);
    assert.ok(!text.includes("\\") && !text.includes("${"),path);
  }
  return texts;
}

function install(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  assert.ok(permitsEval(row,spec.profile),path);
  const global = ctx.__globalObject;
  assert.equal(global,ctx.globalThis,path);
  for (const x of ["global","f","_f","$262"]) assert.equal(x in global,false,path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const fresh = spec.kind === "fresh";
  const hidden = spec.kind === "hidden";
  const dual = path.includes("/if-decl-else-decl-");
  const former = fresh ? undefined : "x";
  const probes = fresh ? [
    [undefined,undefined,"binding is initialized to `undefined`"],descriptorCheck
  ] : [["x","x"],descriptorCheck,...(hidden ? [["inner declaration","inner declaration"]] : []),descriptorCheck];
  assert.equal(probes.length,spec.probes,path);
  const complete = sameChecks(ctx,path,probes);
  let calls = 0, reads = 0, checks = 0, restores = 0, published;
  const inspectBinding = value => expectData(path,global,"f",value,true,!hidden,hidden);
  const inspectFunction = value => {
    inspectBinding(value);
    ordinary(path,value,fnProto,objectProto);
  };
  function inspectAlias(activated) {
    expectData(path,global,"global",global,true,true,false);
    const declared = activated && dual;
    assert.equal("_f" in global,declared,path);
    if (declared) expectData(path,global,"_f",undefined,true,true,false);
  }
  ctx.fnGlobalObject = new Proxy(ctx.fnGlobalObject,{
    apply(fn,receiver,args) {
      assert.equal(reads++,0,path);
      assert.equal(args.length,0,path);
      expectData(path,global,"global",undefined,true,true,false);
      if (fresh) inspectBinding(undefined);
      else assert.equal("f" in global,false,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,global,path);
      return value;
    }
  });
  ctx.__defineProperty = new Proxy(ctx.__defineProperty,{
    apply(fn,receiver,args) {
      assert.equal(fresh,false,path);
      assert.equal(checks,1,path);
      assert.equal(restores++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],global,path);
      assert.equal(args[1],"f",path);
      if (hidden) assert.equal("f" in global,false,path);
      else inspectBinding(former);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,global,path);
      inspectBinding(former);
      return result;
    }
  });
  ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
    apply(fn,receiver,args) {
      const first = checks++ === 0;
      assert.ok(checks <= (fresh ? 1 : 2),path);
      assert.equal(reads,1,path);
      assert.equal(calls,fresh ? 0 : first ? 1 : 3,path);
      inspectAlias(fresh || !first);
      const restore = !fresh && first;
      assert.equal(args.length,restore ? 4 : 3,path);
      const [obj,key,fields,options] = args;
      assert.equal(obj,global,path);
      assert.equal(key,"f",path);
      assert.equal(Object.getPrototypeOf(fields),objectProto,path);
      assert.deepEqual(Reflect.ownKeys(fields),["enumerable","writable","configurable"],path);
      expectData(path,fields,"writable",true,true,true,true);
      expectData(path,fields,"enumerable",!hidden,true,true,true);
      expectData(path,fields,"configurable",hidden,true,true,true);
      if (restore) {
        assert.deepEqual(Reflect.ownKeys(options),["restore"],path);
        expectData(path,options,"restore",true,true,true,true);
      }
      if (first) inspectBinding(former);
      else inspectFunction(published);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,true,path);
      inspectAlias(fresh || !first);
      if (hidden && !restore) assert.equal("f" in global,false,path);
      else inspectBinding(first ? former : published);
      return result;
    }
  });
  if (!fresh) {
    const texts = fragments(source,path);
    const api = Object.create(null);
    const host = {
      evalScript(text) {
        assert.equal(this,api,path);
        assert.equal(arguments.length,1,path);
        assert.ok(calls < texts.length,path);
        const code = texts[calls++];
        assert.equal(text,code,path);
        inspectAlias(calls === 3);
        if (calls < 3) inspectBinding("x");
        else inspectFunction(published);
        const result = new Script(code,{filename:path+"#"+calls}).runInContext(ctx,{timeout:1000});
        inspectAlias(calls >= 2);
        if (calls === 1) {
          assert.equal(restores,1,path);
          inspectBinding("x");
          assert.equal(result,true,path);
        } else if (calls === 2) {
          published = global.f;
          inspectFunction(published);
          // Extra engine observation, ignored by the caller's final check.
          assert.equal(result,published,path);
        } else assert.equal(result,true,path);
        return result;
      }
    }.evalScript;
    Object.setPrototypeOf(host,null);
    Object.defineProperty(api,"evalScript",{value:Object.freeze(host)});
    Object.defineProperty(ctx,"$262",{value:Object.freeze(api)});
  }
  return result => {
    clean();
    complete();
    assert.equal(ctx.eval,evaluator,path);
    assert.equal(reads,1,path);
    assert.equal(calls,fresh ? 0 : 3,path);
    assert.equal(checks,fresh ? 1 : 2,path);
    assert.equal(restores,fresh ? 0 : 1,path);
    inspectAlias(true);
    if (hidden) assert.equal("f" in global,false,path);
    else inspectFunction(fresh ? global.f : published);
    assert.equal(result,fresh ? global.f : true,path);
  };
}

export const annexGlobal = makeObserver(select(cases,"annexGlobal"),install);
export const annexGlobalCompletion = makeObserver(select(cases,"annexGlobalCompletion"),install);

export function validateAnnexGlobalCompletion(row) {
  const {path} = row;
  const spec = annexGlobalCompletion.get(path);
  assert.ok(spec && permitsEval(row,"annexGlobalCompletion"),path);
  assert.deepEqual(row.features,[],path);
  return spec;
}

export function observeAnnexGlobalCompletion(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,annexGlobalCompletion.paths.length);
  const observed = new Set();
  for (const {row,source} of selection) {
    const spec = validateAnnexGlobalCompletion(row);
    const {path} = row;
    assert.ok(!observed.has(path),path);
    assert.equal(sha256(source),spec.sha256,path);
    const strings = verifyEval(row,"annexGlobalCompletion",harness);
    assert.equal(strings,true,path);
    const ctx = scriptContext({codeGeneration:{strings,wasm:false}});
    for (const file of row.harness) {
      new Script(harness.get(file),{filename:file}).runInContext(ctx,{timeout:1000});
    }
    const complete = annexGlobalCompletion.monitor(ctx,row,"sloppy",spec,source);
    complete(new Script(source,{filename:path}).runInContext(ctx,{timeout:1000}));
    observed.add(path);
  }
  return observed.size;
}
