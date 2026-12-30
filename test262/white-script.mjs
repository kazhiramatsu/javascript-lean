import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings, sameChecks } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/line-terminators/S7.3_A5.4.js",{"sha256":"1cabb856757465a17d72950b0b6a0f23ceb69180e41917f8a7658e16c975f1e6","kind":"empty","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/line-terminators/between-tokens-cr.js",{"sha256":"701e94b6644bcbd1494ae7347705a30b825457e173388410b3110398173b276c","kind":"assignment","probes":0,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/line-terminators/between-tokens-lf.js",{"sha256":"0b5d3ef4efd5b223e63ba6eed0a899d246a2717f2f444f443995bb93dee36361","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/line-terminators/between-tokens-ls.js",{"sha256":"c1280e37ac2eca4893661479ee276e6daf76fd0bda2190f088713a455ff8b11b","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/line-terminators/between-tokens-ps.js",{"sha256":"47456e16b22b809fcdd76e1b7e01fd4df05f5fc6db7f96b69c5c71ecbafd1042","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/line-terminators/comment-multi-cr.js",{"sha256":"d3065658e4df8ff6ccf768d3fc1e96dea7adf8ff35fbaf1cc0b9d14d588163a4","kind":"assignment","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A2.1_T2.js",{"sha256":"968889d824476f415a0542d0fca8f2339b58d3237aa853f728bc6c71728d89c7","kind":"raw","probes":0,"profile":"whiteScript","dynamic":false,"n":null}],
  ["test/language/white-space/S7.2_A2.2_T2.js",{"sha256":"9365a198e52e5f77eceec7f3debe408eeafee8b74df2f38faf14a43c6148f47b","kind":"raw","probes":0,"profile":"whiteScript","dynamic":false,"n":null}],
  ["test/language/white-space/S7.2_A2.3_T2.js",{"sha256":"96bdcc326f95933488ee08b36acc707574d55795ffb7e91ef76cdd284253938f","kind":"raw","probes":0,"profile":"whiteScript","dynamic":false,"n":null}],
  ["test/language/white-space/S7.2_A2.4_T2.js",{"sha256":"d46a29b13993d9d1c02e9aa7a7ce88f3591dfc8e0cb9139113e8fb2026b8326f","kind":"raw","probes":0,"profile":"whiteScript","dynamic":false,"n":null}],
  ["test/language/white-space/S7.2_A2.5_T2.js",{"sha256":"14302b839e60223e6b1a92c9621001c316f6035245917d08d910c2c67a63537d","kind":"raw","probes":0,"profile":"whiteScript","dynamic":false,"n":null}],
  ["test/language/white-space/S7.2_A3.1_T2.js",{"sha256":"a317e76c461c8efb08c3a6d4baf8e8b156c16aa2f7c1fc357b6e7969e14a0fe6","kind":"single","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A3.2_T2.js",{"sha256":"97886670b4de211a3b0496b50400efa15da53a1ed200e86fc35c96cab0d28e70","kind":"single","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A3.3_T2.js",{"sha256":"db0297f7b4b19f39b982ec6cb2d9123bbaaefd83b116e75e15377afb79104c03","kind":"single","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A3.4_T2.js",{"sha256":"97b9285a157ee5409c7a66e2bf4ee203016b461a42a49c27e26d554a9c20d16b","kind":"single","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A3.5_T2.js",{"sha256":"2c06db8ba1d76abd676fa9edb82383537e93d61fdc95a68f8d32c0c77bdeb611","kind":"single","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A4.1_T2.js",{"sha256":"cfa5a198bb98135e86f9821a2b162528201fa4663b96cc44b3c8a9c5ef9b84cd","kind":"multi","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A4.2_T2.js",{"sha256":"27bb5cab3f275f1890ba3a07ecc9bd638718a433487fb5b56058a1d0d07f8a00","kind":"multi","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A4.3_T2.js",{"sha256":"14a0dd55d33c4ccd5000414aa3bfe44fec0afdf1e7259452f3d07312552508b5","kind":"multi","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A4.4_T2.js",{"sha256":"ef4a04ab78e3c62aaac85bd7553aecdf80e17632af90c4f25776a3339100d0e3","kind":"multi","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/S7.2_A4.5_T2.js",{"sha256":"4347eb4ca225ed9c4d3b3307923208c486e84599eb824b485524513a8857f98a","kind":"multi","probes":0,"profile":"whiteScript","dynamic":false,"n":0}],
  ["test/language/white-space/between-form-feed.js",{"sha256":"bc2c1491c7e026bd18246657e736b41ba23f9cbb21e3392e88c59f2cc273584b","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/white-space/between-horizontal-tab.js",{"sha256":"0165aca2ec0d39c8c11d4a922e20ac9db99c1c40cef9bc7d03bdbe3ec7a6b9d5","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/white-space/between-nbsp.js",{"sha256":"620c6f8edadc0a0f4409c7e0ef17491253e8a41f4f6b25616e0088dba76937dd","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":2}],
  ["test/language/white-space/between-space.js",{"sha256":"565b51d61fafc2c0e45f398a677aa62065e4c5173264ad1ec0793808d63138ee","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":2}],
  ["test/language/white-space/between-vertical-tab.js",{"sha256":"e60f013787276493a26b19ff09ef311eab12d0aa2004eafdc1347945be18fbb2","kind":"between","probes":1,"profile":"whiteScript","dynamic":false,"n":1}],
  ["test/language/white-space/comment-multi-form-feed.js",{"sha256":"420e368f4de8d2a078bfab75f9a116c75ea7619217de87d175c498b2e5a31574","kind":"evalMulti","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-multi-horizontal-tab.js",{"sha256":"8417e76ae3eb0309f81c083cef9e8b7571a6adc631200ef5084e0ae1e397e8de","kind":"evalMulti","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-multi-nbsp.js",{"sha256":"fbc163402c77510e4e93059dee45612c8a63fe23000c93f70a4ff631e49c2ca9","kind":"evalMulti","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-multi-space.js",{"sha256":"cbe251e575e9ec40dd676d90563bb5931f97790bad8317f4136ec190c71de8c9","kind":"evalMulti","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-multi-vertical-tab.js",{"sha256":"5ff4ad7875170827da5bf0b036a57e3ac734a727b98a4821b3cca737d4456afa","kind":"evalMulti","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-single-form-feed.js",{"sha256":"fc1c31b680e9d4ce541529889df793f73bb0b9565c2c41f2284dba1e12aa6352","kind":"evalSingle","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-single-horizontal-tab.js",{"sha256":"0b13a46486136d8b62efaeb5682c60cfedd98f4fe4d2c43a29b8477eefc63d5d","kind":"evalSingle","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-single-nbsp.js",{"sha256":"655ff14f674bcd61d01eb83e761c721151c88162d07466125c45842832fa22d6","kind":"evalSingle","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-single-space.js",{"sha256":"1223c178c4408b329e0782103dff0eb66b46fe67d548546c4d86131d0621af0a","kind":"evalSingle","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/comment-single-vertical-tab.js",{"sha256":"fb59b9ca2642c20924308661b7b22953da55fe51deffe31fd7a24a137159a3c7","kind":"evalSingle","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":0}],
  ["test/language/white-space/mongolian-vowel-separator-eval.js",{"sha256":"6b2139d618919e96d0b9fdee14b451136fef101cfe967a3e31c99a3385d14ac6","kind":"syntax","probes":1,"profile":"whiteScriptEval","dynamic":true,"n":null}],
  ["test/language/white-space/string-form-feed.js",{"sha256":"2f044164e0ce7d1cd720a42cb67253838966c69021b2681389750fcc3fb34cb4","kind":"evalText","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":null}],
  ["test/language/white-space/string-horizontal-tab.js",{"sha256":"882e36d5bd5b3478fb8a46c73a717e0eeaaf5683c86e09f3958adf99dd8515dc","kind":"evalText","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":null}],
  ["test/language/white-space/string-nbsp.js",{"sha256":"491a77b96bb9c008a36310efbafe96a279113d4a2a22bd1995a0662cfe43559d","kind":"evalText","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":null}],
  ["test/language/white-space/string-space.js",{"sha256":"8c577e14d668318ee44223c902fe661db0dcd1e4866b288b9250c21fadcbc6db","kind":"evalText","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":null}],
  ["test/language/white-space/string-vertical-tab.js",{"sha256":"3eca3990e938a55ceb8fde6a2ca0e74e037b7d761206b370a7387ad52e9aee5b","kind":"evalText","probes":0,"profile":"whiteScriptEval","dynamic":true,"n":null}],
]);

const profiles = new Map([
  ["whiteScript",{flags:[],modes:["sloppy","strict"]}],
  ["whiteScriptEval",{flags:[],modes:["sloppy","strict"]}],
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

// Altering the eval binding would turn direct calls into indirect eval.
// Only observe the harness and the resulting global descriptor.
function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const original = ctx.eval;
  const Syntax = ctx.SyntaxError;
  const before = noFailure(ctx,path);
  for (const name of ["x","foo","var\u180efoo"]) assert.equal(name in ctx,false,path);
  const same = sameChecks(ctx,path,spec.kind === "between" ? [[spec.n,spec.n]] : []);
  let thrown = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(target,receiver,args) {
      assert.equal(spec.kind,"syntax",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],Syntax,path);
      const observed = new Proxy(args[1],{
        apply(callback,self,params) {
          try { return Reflect.apply(callback,self,params); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),Syntax.prototype,path);
            assert.equal(e.constructor,Syntax,path);
            ++thrown;
            throw e;
          }
        },
      });
      return Reflect.apply(target,receiver,[Syntax,observed]);
    },
  });
  return result => {
    assert.equal(result,undefined,path);
    before();
    same();
    assert.equal(thrown,spec.kind === "syntax" ? 1 : 0,path);
    assert.equal(ctx.eval,original,path);
    const expected = spec.n === null ? new Map() : new Map([["x",spec.n]]);
    bindings(ctx,path,["x","foo","var\u180efoo"],expected);
  };
}

export const whiteScript = makeObserver(select(cases,"whiteScript"),monitor);
export const whiteScriptEval = makeObserver(select(cases,"whiteScriptEval"),monitor);
