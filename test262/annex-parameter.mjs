import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/language/function-code/block-decl-func-init.js",{"sha256":"c0df9b09b7c327b9e150f556e4b138d5cdf7d751e4036fbe952e4d4ad077196c","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/block-decl-func-skip-dft-param.js",{"sha256":"35422a157d736bcb7fcd04fb79da9d50bc2863081ec73cdb84f73f4f8c56eeb1","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/block-decl-func-skip-early-err.js",{"sha256":"4a5856a5a51db64a8894b0002eb953c055cfca5aa3dfc5a7d5e8e11a0eece314","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/block-decl-func-skip-param.js",{"sha256":"c44a1d8839662c4263c7ffd4cbf2508b532762e78ca0b75af4ae90ab559ad074","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-init.js",{"sha256":"c1ffa6f299f186c8ddab567d366e0c1227e3e8a430aa38f20ea36666de34eb53","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-dft-param.js",{"sha256":"d15f58a88a0512fc422837a90c448943f58ee4e1f65579175ad6603c443c590d","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-early-err.js",{"sha256":"ed6c489d73feab4475761b0c7be336b15bed1be1a489b657d3676b7750914a53","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-a-func-skip-param.js",{"sha256":"aa7810047837bab925e61655397cf5506da08eeac2beec663a4df674b1655316","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-init.js",{"sha256":"dd5584a97d38d9e7bce644b8aa344649041d3fc694b89de0ce86812dc4f516ed","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-dft-param.js",{"sha256":"96df0f6dfde8dc80412242ad710121073bfeb72bc08087e2cfe0a6fa62a349ef","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-early-err.js",{"sha256":"0356bfd7f8ef8d133a4598eb92d7cdd9d31b43d41b5e438edc80705ea37ec538","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-decl-b-func-skip-param.js",{"sha256":"6462d12c5e79a663af852e35651130eb314636b80224d12b01e0014ac885c0d4","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-init.js",{"sha256":"806139d9274b7e707f4499141f633a4d8195f00839cbbb3c89896385c465c1e4","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-dft-param.js",{"sha256":"6e1cdd15b48eec60bf1bd81a4d090895ffabd31ac316cf3aaffa4ae3ad3460ad","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-early-err.js",{"sha256":"3a98915f808b829b0e6c862dbb9d805df5cae6a7bd8b61842a1501cd3693a611","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/if-decl-else-stmt-func-skip-param.js",{"sha256":"0bc2151e025c969cfae71dbfeed81f3fc78582ee64b152682772e7670f748cb5","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-init.js",{"sha256":"2ab54664635af7c8c333370f082d361c108da11c5281041192f8a41db40093df","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-dft-param.js",{"sha256":"bcd9bbe49c5a51cefd7fae4e45195b3ebb6b0b6b4c86d004e16673b72c723e00","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-early-err.js",{"sha256":"edf8d32970d8858145d97ea4a45940ae7cce512d3ae25295ea24b3f9bb7d9e8a","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/if-decl-no-else-func-skip-param.js",{"sha256":"7f839488e478a2435602e31c622cdc85170bf8d617ddb150b1d67aaa4dfd77ce","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-init.js",{"sha256":"01e79843f6a67bba834289c6d374b8b356e6e0c33590f272678c0dff547e1532","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-dft-param.js",{"sha256":"76ece7b33155bbafaf2a7e11736cd97c0243c15f32f7415e2a19320162bf667f","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-early-err.js",{"sha256":"0f4a6a48f4a81dcfcf025adf1f28ff2520a0d21beb908da3a089b03dd5a62bed","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/if-stmt-else-decl-func-skip-param.js",{"sha256":"591d17561dc1499c90f030e60966473a12b2563fb18d784c4cea73b7c30f2ff3","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-init.js",{"sha256":"71ddefa847fa59b5e9b98d1ea5c7e6ec2c94b4f080741fc4cc2165519ae718cf","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/switch-case-func-skip-dft-param.js",{"sha256":"01b25ea0df985925092c2573dd26656e2dc4e433b65747a5ba23222fa78998da","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-skip-early-err.js",{"sha256":"4f061f944a21e480df996c5f5123c481b1bd0d15a2505ee2646049ec173d83e1","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/switch-case-func-skip-param.js",{"sha256":"cbc3f13aacc6ee7b3e347b8051bea6f8049987fa86fc3d637e4bf4aeebf228e4","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-init.js",{"sha256":"48b1247e8775157a7292a1a18e91713444a7870efc67f1f6240b31cd7bda2728","profile":"annexParameter","kind":"init","probes":3}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-dft-param.js",{"sha256":"defaaf5fa7d326217b28f4f2c92926d38c832b941a504681ba83baa5d4cefa76","profile":"annexParameter","kind":"skip-dft-param","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-early-err.js",{"sha256":"4a3a42f8d0b6665069ab89f2e967a0949a83600efeef4c321783fe474ba3e3ff","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-func-skip-param.js",{"sha256":"e589ea304ae769a7b75b41182a1e7c8d55aae75ae117d494d6037c445083bef9","profile":"annexParameter","kind":"skip-param","probes":2}],
  ["test/annexB/language/global-code/block-decl-global-skip-early-err.js",{"sha256":"5d70929979625009f01efe889d7b45015538da5f80b9a0d08b64caaae9ff7991","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-a-global-skip-early-err.js",{"sha256":"4ecaeebba4a39f9d99dde71dd0b6ce2f02a6248f6676f7120b12cab1b054d3de","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-decl-b-global-skip-early-err.js",{"sha256":"1ee55ce735661cea7bc509795f6f55bfec30b2beb195434a2b8d04edc0cf52f9","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/if-decl-else-stmt-global-skip-early-err.js",{"sha256":"97c070f228d8ca6c3d2639399cd5913711a114e95b12f8a0604a32942c6c9b97","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/if-decl-no-else-global-skip-early-err.js",{"sha256":"6b1d803dbc9cfd94a1d1cda5af9377ed49ce66037964bdfc1fc495c3c0796e00","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/if-stmt-else-decl-global-skip-early-err.js",{"sha256":"061889a17d620132b58c4d6c64811cc8847aff4d28829fc8f4a3bc4d6d664809","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/switch-case-global-skip-early-err.js",{"sha256":"9b899907cbd36dc2c30e12a6881784ccb4f3670dfb5a1d025dff6d4e388896be","profile":"annexParameter","kind":"skip-early-err","probes":2}],
  ["test/annexB/language/global-code/switch-dflt-global-skip-early-err.js",{"sha256":"b6bded17e3572a8327187f1f52d9f12461604e1f54d569b0a9267c44cb850e21","profile":"annexParameter","kind":"skip-early-err","probes":2}],
]);

const profiles = new Map([["annexParameter",{flags:["generated","noStrict"],modes:["sloppy"]}]]);
export const {verifyEval, requireSource} = pinned(cases,profiles);

function probes(ctx,path,spec) {
  const ref = ctx.ReferenceError;
  const intrinsics = ctx.assert;
  const rows = spec.kind === "init" ? [
    ["sameValue",undefined,undefined,"binding is initialized to `undefined`"],
    ["sameValue",123,123,"binding is mutable"],
    ["throws",ref,null,"global binding is not created"]
  ] : [
    ["sameValue",123,123,"binding is not initialized to `undefined`"],
    ["sameValue",123,123,"value is not updated following evaluation"]
  ];

  assert.equal(rows.length,spec.probes,path);
  let seen = 0, thrown = 0;
  for (const method of ["throws","sameValue"]) {
    intrinsics[method] = new Proxy(intrinsics[method], {
      apply(fn,receiver,args) {
        assert.equal(receiver,intrinsics,path);
        assert.ok(seen < rows.length,path);
        const [expected,...values] = rows[seen++];
        assert.equal(expected,method,path);
        assert.equal(args.length,values.length,path);
        for (let i=0;i<args.length;i++) {
          if (method === "throws" && i === 1) continue;
          assert.equal(args[i],values[i],path);
        }
        if (method === "throws") {
          assert.equal(typeof args[1],"function",path);
          assert.equal(args[1].length,0,path);
          let called = false;
          args[1] = new Proxy(args[1],{
            apply(callback,self,params) {
              assert.equal(called,false,path);
              called = true;
              assert.equal(params.length,0,path);
              try { return Reflect.apply(callback,self,params); }
              catch (error) {
                assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
                thrown++;
                throw error;
              }
            }
          });
        }
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  return () => {
    assert.equal(seen,rows.length,path);
    assert.equal(thrown,spec.kind === "init" ? 1 : 0,path);
  };
}

export const annexParameter = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  const names = ["f","_f","init","after","changed"];
  for (const x of names) assert.equal(x in ctx,false,path);
  const clean = noFailure(ctx,path);
  const complete = probes(ctx,path,spec);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    const expected = new Map();
    if (path.includes("/function-code/")) {
      expected.set("init",spec.kind === "init" ? undefined : 123);
      expected.set(spec.kind === "init" ? "changed" : "after",123);
    } else if (path.includes("/if-decl-else-decl-")) {
      expected.set("_f",undefined);
    }
    bindings(ctx,path,names,expected);
  };
});
