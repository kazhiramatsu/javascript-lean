import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/block-scope/return-from/block-const.js",{"sha256":"0dcdccb7b23beaaaefc5ef86711418170830e35bb8d78ab22682110b6c932167","kind":"returnedConst","probes":1,"decl":"fn","arity":0}],
  ["test/language/block-scope/return-from/block-let.js",{"sha256":"94c4cfdca0c03e248fec343d7a06738fbb6bf7a879051d74c240a17af46a9c13","kind":"returnedLet","probes":1,"decl":"fn","arity":0}],
  ["test/language/block-scope/shadowing/catch-parameter-shadowing-catch-parameter.js",{"sha256":"326608cb896f8258ef21b1fd61238f5b1d4275de09514742cfb9cdd9b9677693","kind":"nestedCatch","probes":4,"decl":"fn","arity":0}],
  ["test/language/block-scope/shadowing/catch-parameter-shadowing-function-parameter-name.js",{"sha256":"02b2535873f45f5dce1bc0920dad0611a43223f705a7ef649396dfc37b7f4620","kind":"shadowParam","probes":2,"decl":"fn","arity":1}],
  ["test/language/block-scope/shadowing/catch-parameter-shadowing-let-declaration.js",{"sha256":"66dcc849542a6af64f3365dbd56412cbc523805de783e47a93afa3af7021ea86","kind":"shadowLet","probes":3,"decl":null,"arity":0}],
  ["test/language/block-scope/shadowing/catch-parameter-shadowing-var-variable.js",{"sha256":"ce05177764937d0e98738d063115084279407477bc50b2820a8fe4ba8655f5b3","kind":"shadowVar","probes":2,"decl":"fn","arity":0}],
  ["test/language/block-scope/shadowing/const-declaration-shadowing-catch-parameter.js",{"sha256":"4c31898e262672274ce4508e41c2315c9b5a6af4cff3477be3d2b5a064ea4edf","kind":"shadowCatchConst","probes":3,"decl":"fn","arity":0}],
  ["test/language/block-scope/shadowing/const-declarations-shadowing-parameter-name-let-const-and-var-variables.js",{"sha256":"e5bf53fa968e69c7ea69b75a7f4824d44a233a354a78590f28d9025628b742a8","kind":"fourConst","probes":8,"decl":"fn","arity":1}],
  ["test/language/block-scope/shadowing/dynamic-lookup-from-closure.js",{"sha256":"5f451a409c640fc30de628860b3486c51d13f31a4f30e9e62f98d1113793bec5","kind":"capturedFn","probes":6,"decl":"fn","arity":1}],
  ["test/language/block-scope/shadowing/dynamic-lookup-in-and-through-block-contexts.js",{"sha256":"a237cfd0a975def3ea28e17d1dd4ed76388bcb37a441b760318e1c06b170a417","kind":"throughFn","probes":6,"decl":"fn","arity":1}],
  ["test/language/block-scope/shadowing/hoisting-var-declarations-out-of-blocks.js",{"sha256":"52427418664472b63321bfb9edc75e4fabd531236fe7abb13bb8a62206faad16","kind":"hoisted","probes":2,"decl":"fn","arity":0}],
  ["test/language/block-scope/shadowing/let-declaration-shadowing-catch-parameter.js",{"sha256":"1bb7e6a03785ac5e34b0b1315346a707c46c6681228208b38acf5036d13f1023","kind":"shadowCatchLet","probes":2,"decl":null,"arity":0}],
  ["test/language/block-scope/shadowing/let-declarations-shadowing-parameter-name-let-const-and-var.js",{"sha256":"ac1fd1f56ee5dc3183c2adbda9cfe309bbd2f6c601ed5868e57b483b4f4d3ea8","kind":"fourLet","probes":4,"decl":"fn","arity":1}],
  ["test/language/block-scope/shadowing/lookup-from-closure.js",{"sha256":"de09dcd476a3b4db6d3b0dbc345506612b346567f578a7d5020e96a7b60d9dd6","kind":"capturedF5","probes":6,"decl":"f5","arity":1}],
  ["test/language/block-scope/shadowing/lookup-in-and-through-block-contexts.js",{"sha256":"c21999655df19f904327db1bbf6f6c81ce9ec0c801a517281c84b8c5c1e21735","kind":"throughOther","probes":6,"decl":"fn","arity":1}],
  ["test/language/block-scope/shadowing/parameter-name-shadowing-catch-parameter.js",{"sha256":"c8a7da776a072bd587645a6d46a2862d87de80208d4b4bbd8f439e808358f5ca","kind":"paramCatch","probes":3,"decl":"fn","arity":0}],
  ["test/language/block-scope/shadowing/parameter-name-shadowing-parameter-name-let-const-and-var.js",{"sha256":"86d617605a10c685f29dfe2367cf57a9de8ab7585109f83c5ad6e199fa0a81a8","kind":"fourParams","probes":8,"decl":"fn","arity":1}],
]);


const through = [1,2,3,4,5,6];
const four = [2,2,2,2,1,1,1,1];
const values = new Map([
  ["returnedConst",[9]], ["returnedLet",[9]],
  ["nestedCatch",["stuff4",3,"stuff3",1]], ["shadowParam",["stuff1",2]],
  ["shadowLet",["stuff2",4,3]], ["shadowVar",["stuff3",1]],
  ["shadowCatchConst",[3,"stuff3",1]], ["fourConst",four],
  ["capturedFn",through], ["throughFn",through],
  ["hoisted",[1,undefined]], ["shadowCatchLet",[3,"stuff1"]],
  ["fourLet",[2,2,2,2]], ["capturedF5",through], ["throughOther",through],
  ["paramCatch",[3,"stuff3",1]], ["fourParams",four],
]);
const names = ["a","b","c","d","x","y","z","u","v","one","f","fn","f5"];

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const replies = values.get(spec.kind);
  assert.equal(replies.length,spec.probes,path);
  for (const x of names) assert.equal(x in ctx,false,path);
  const checks = sameChecks(ctx,path,replies.map(x => [x,x]));
  const clean = noFailure(ctx,path);
  const proto = ctx.Function.prototype;
  return result => {
    assert.equal(result,undefined,path);
    checks();
    clean();
    const exposed = new Map();
    if (spec.decl !== null) {
      const fn = ctx[spec.decl];
      assert.equal(typeof fn,"function",path);
      assert.equal(fn.name,spec.decl,path);
      assert.equal(fn.length,spec.arity,path);
      assert.equal(Object.getPrototypeOf(fn),proto,path);
      exposed.set(spec.decl,fn);
    }
    bindings(ctx,path,names,exposed);
  };
}
export const blockBindings = makeObserver(cases,monitor);
