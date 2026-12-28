import { alternate, expectData, ordinary } from "./annex-eval-common.mjs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-global-init.js",{"sha256":"b1d919d53ef75103ab6a839a5f53f7996e038dfd5840ff0055bec109105765ea","initial":"fixed","block":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-existing-non-enumerable-global-init.js",{"sha256":"87877bae4578869bf320d1e40b63725bfcd51ee51bd22c0a28b2a46d5c606428","initial":"hidden","block":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-init.js",{"sha256":"f2949c6f0a3239d560cd0852982b2ee2901592e1d284120f48ce574d8266ae3b","initial":"fresh","block":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-global-init.js",{"sha256":"ec721abdad06466e64753e3b2a86584ae688abd64c89c4621af256c4cce770e1","initial":"fixed","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-existing-non-enumerable-global-init.js",{"sha256":"4777d3de595f6f7287f37a8cbb991f4390a847245ee7ffb03f28529fa64439f7","initial":"hidden","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-init.js",{"sha256":"fc17ed17fa3f87dcddb89355c1e36d334eea4e65589c683ac04a28ae36677fbe","initial":"fresh","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-global-init.js",{"sha256":"cac523f4af714337521ee50193258a06b37f599d229d79078d396037152d8d40","initial":"fixed","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-existing-non-enumerable-global-init.js",{"sha256":"15dd4b84ae61ba75b7e33e168cce4ce63c5bddc5ad76154276d403f243d954d0","initial":"hidden","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-init.js",{"sha256":"4934927d1f2cc3e96958847e24ea7e139c9eaa8063e3e548ef9b926fee9afd2e","initial":"fresh","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-global-init.js",{"sha256":"d81998d9c8a4d07b888f179e813927616212fb693a703e804df2e01c5d327bcc","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-existing-non-enumerable-global-init.js",{"sha256":"288e7901c6c3d3623f7ce60b48748d35962970a6bd1f24476053ecd57ddadf21","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-init.js",{"sha256":"60a77c4221013b3587fedebc54354bb0be2fcb0a855490411c344375b7942ba5","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-global-init.js",{"sha256":"2808954042bf2bf569798c1c6e9fa7ea6013b84f092604163ff82c90f62a4c96","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-existing-non-enumerable-global-init.js",{"sha256":"9dd12067fea7ee1b65ffa9e4d2ad822b6d97ab5f996c9551920c5db8f87aad97","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-init.js",{"sha256":"446706c2780a0626b18382538ec6a943eb7bd0a22ec4eac7e510fa5a1617512d","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-global-init.js",{"sha256":"9ed331eb49f718574f18e20820f6ea83c6e0573a45c942c927cc2e65259ab1ad","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-existing-non-enumerable-global-init.js",{"sha256":"7ec6ff3ffa84b6144e052ab3440d26ee700a63f8768ffeb3be371918f54e8405","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-init.js",{"sha256":"772082e8e31b447b9bfe72995f82563c124703656e0adde0e31231567304ae89","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-global-init.js",{"sha256":"789bafae20ddb66791195c2d33074e76f52786e708a74ec7f61b9858b38a867a","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-existing-non-enumerable-global-init.js",{"sha256":"f327b935e3d0363b5d88f9747b6c6cde8ea8d50d344d6897a1e8f967001c4686","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-init.js",{"sha256":"4e4160f7c4886a0ec3b21f7ce649dc50a017adfdf2e371ca0772ea223c6ae66f","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-global-init.js",{"sha256":"2fac1107b93c32f2f1185b994a985f730347a7178ccfd83d89f75f87d68b8f4d","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-existing-non-enumerable-global-init.js",{"sha256":"9e4a3721319935cedb684b3bb9884778fc6b607b124774f15597d5a32d1bdecd","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-init.js",{"sha256":"f0c4256406d514f1386a2ac19a074c16cf918b3893ee65c2e1bb5db4c912f119","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-global-init.js",{"sha256":"149e89e6dd0511daf0afa787d28fca376cdbaec863d9b1d02dfa857f7f46958a","initial":"fixed","block":true,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-existing-non-enumerable-global-init.js",{"sha256":"9de4658729e52f6cafff490c00a1b69294b27a05d7916121a3cc375329793463","initial":"hidden","block":true,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-init.js",{"sha256":"652b9326ba8295fec5d9f3b504e302d4a7a145a39a5b0a965eee167896bb8bc5","initial":"fresh","block":true,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-global-init.js",{"sha256":"566782efbb96444d84c6e3c30d3465fa3a7f4fb93e6b015c1ddfa2b00ceea3e8","initial":"fixed","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-existing-non-enumerable-global-init.js",{"sha256":"1186b811847d8acb8fc4dae526d2e1e1fbb2efec5dbb953256c29d4ec427b453","initial":"hidden","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-init.js",{"sha256":"e22df90e766d2b4e87776e4cf98d527b4091e4cc8e2114d65dfdd14e1015ed19","initial":"fresh","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-global-init.js",{"sha256":"6e35cfd8cad00e3541b1e0fe53362b1f3631fafb04602e5b4bf9ab79105a518e","initial":"fixed","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-existing-non-enumerable-global-init.js",{"sha256":"fa5dd835def1f057640d1dedddce390ab17c890e1af555d196dd575cb0334205","initial":"hidden","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-init.js",{"sha256":"3e3f1e804c2f0ec2996d1f2bbc3fa88d218cce7e779146f554b4426d217d0736","initial":"fresh","block":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-global-init.js",{"sha256":"dcd8f3f140f8952d50ba42faf486e0cb828a8e00c0e38b06d01de1163f7a724b","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-existing-non-enumerable-global-init.js",{"sha256":"69e7ce4c8e6db4e21e36d631e843a248afb2f2eda927d065f417c0b6e2086244","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-init.js",{"sha256":"741aa894ad43258cb524609c49d596001f964c25e45627c3ff182db4bc9f3d08","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-global-init.js",{"sha256":"d6c4916d64771e04b057dc04b6cc011af556df70372130a25f11bb82292c12e3","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-existing-non-enumerable-global-init.js",{"sha256":"7165bf7aeda788f49445d4d97de3aaa0944d86f61e9807dc4c7f2b41a6c90561","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-init.js",{"sha256":"f0b99682b7ade35e80f3259c9e689c13a41b7cca6d0006317300b645f831c3e7","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-global-init.js",{"sha256":"c813e2efcc064bdd132f70c4d13cd0bf88f5c2f486892b7f7aa0f8ed576dab00","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-existing-non-enumerable-global-init.js",{"sha256":"2a5c07823b2e3541213533e52d76204c5c9036620aaede01cc6d01179524524b","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-init.js",{"sha256":"6dc625eaef0e20e6919cbbbbbcaa5c721914fe308a0bb6acc5a665bf4f6ceb5d","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-global-init.js",{"sha256":"83c984b3db3ea41f9acda6ca3b41be37bf635887d6cab1bdef995a91c69dd165","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-existing-non-enumerable-global-init.js",{"sha256":"6b31269d12865785ffbcf69d477e30c903a00ecbedf1f65fbbc1cbe665f2f727","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-init.js",{"sha256":"7ad4a24d75d03f2dc8d9fde51ac8c45a2ca43a49d315ce197320e90d624b7bb1","initial":"fresh","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-global-init.js",{"sha256":"899728bcf909827d7051633a0dccafe8517bc889f80e1065cef02a7a77fba52b","initial":"fixed","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-existing-non-enumerable-global-init.js",{"sha256":"c43cf2a3eaaa809f372f24f096cb4718e8e0fa036fcb29447a13edd81d538da2","initial":"hidden","block":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-init.js",{"sha256":"c0ecf4aacda2452031d7c8eaa045c55d371988a6813da527e0947bf0e5f56c66","initial":"fresh","block":false,"alternate":false}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["fnGlobalObject.js","c1cdfdd80333c70a2567377331788555c10fefc50c4cb0c573170baa8864ac1a"],
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakSet();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "annexProperty" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["generated","noStrict"]) && sameList(row.includes,["fnGlobalObject.js","propertyHelper.js"]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexProperty") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


const descriptorCheck = [
  "object","object","The desc argument should be an object or undefined, [object Object]"
];

export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexProperty"),path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const global = ctx.__globalObject;
  assert.equal(global,ctx.globalThis,path);
  assert.equal("f" in global,false,path);
  assert.equal("_f" in global,false,path);
  const clean = noFailure(ctx,path);
  let reads = 0;
  ctx.fnGlobalObject = new Proxy(ctx.fnGlobalObject,{
    apply(fn,receiver,args) {
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,global,path);
      reads++;
      return result;
    }
  });
  assert.equal("global" in global,false,path);
  const fresh = spec.initial === "fresh";
  const enumerable = spec.initial !== "hidden";
  const configurable = spec.initial !== "fixed";
  const former = fresh ? undefined : "x";
  const complete = sameChecks(ctx,path,fresh ? [
    [undefined,undefined,"binding is initialized to `undefined`"],descriptorCheck
  ] : [
    ["x","x","binding is not reinitialized"],descriptorCheck,
    ["function","function"],descriptorCheck
  ]);
  let restores = 0, checks = 0, published;
  const inspectBinding = value => expectData(path,global,"f",value,true,enumerable,configurable);
  const inspectFunction = value => {
    inspectBinding(value);
    ordinary(path,value,fnProto,objectProto);
  };
  function inspectAlias() {
    expectData(path,global,"global",global,true,true,true);
    alternate(path,global,spec.alternate);
  }
  ctx.__defineProperty = new Proxy(ctx.__defineProperty,{
    apply(fn,receiver,args) {
      assert.equal(fresh,false,path);
      assert.equal(checks,1,path);
      assert.equal(restores++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],global,path);
      assert.equal(args[1],"f",path);
      if (configurable) assert.equal("f" in global,false,path);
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
      assert.equal(reads,fresh ? 1 : 2,path);
      inspectAlias();
      const restore = !fresh && first;
      assert.equal(args.length,restore ? 4 : 3,path);
      const [obj,key,fields,options] = args;
      assert.equal(obj,global,path);
      assert.equal(key,"f",path);
      assert.equal(Object.getPrototypeOf(fields),objectProto,path);
      assert.deepEqual(Reflect.ownKeys(fields),["enumerable","writable","configurable"],path);
      expectData(path,fields,"writable",true,true,true,true);
      expectData(path,fields,"enumerable",enumerable,true,true,true);
      expectData(path,fields,"configurable",configurable,true,true,true);
      if (restore) {
        assert.deepEqual(Reflect.ownKeys(options),["restore"],path);
        expectData(path,options,"restore",true,true,true,true);
      }
      if (first) inspectBinding(former);
      else inspectFunction(published = global.f);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,true,path);
      inspectAlias();
      if (configurable && !restore) assert.equal("f" in global,false,path);
      else inspectBinding(first ? former : published);
      return result;
    }
  });
  return result => {
    clean();
    complete();
    assert.equal(ctx.eval,evaluator,path);
    assert.equal(reads,fresh ? 1 : 2,path);
    assert.equal(checks,fresh ? 1 : 2,path);
    assert.equal(restores,fresh ? 0 : 1,path);
    inspectAlias();
    if (spec.initial === "hidden") assert.equal("f" in global,false,path);
    else inspectFunction(fresh ? global.f : published);
    // Separate from the assertions about the two helper effects. An
    // eval-only Script uses the normal empty declaration convention.
    assert.equal(result,!fresh || spec.block ? true : undefined,path);
  };
});
