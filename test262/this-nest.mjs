import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/function-code/10.4.3-1-10-s.js",{"sha256":"379893d7406614f6d24661dcb6dd6d1af5ec032025da2788389975cd03aa58ba","profile":"thisNestSloppy","kind":10,"probes":1}],
  ["test/language/function-code/10.4.3-1-10gs.js",{"sha256":"7b1872010e6a7b4adf214db217eef64a85c61b885fee400a6b9e71adce795ff2","profile":"thisNestSloppy","kind":10,"probes":0}],
  ["test/language/function-code/10.4.3-1-11-s.js",{"sha256":"2c9942baf172b2a9c757a7025cc413fb69f1cf3ee005241f2f7e7b0fabc63099","profile":"thisNestStrict","kind":11,"probes":1}],
  ["test/language/function-code/10.4.3-1-11gs.js",{"sha256":"585c27f6dc2406142cd219af9bab972e3b7b5be05770f9c1fb41d6dad1671e59","profile":"thisNestStrict","kind":11,"probes":0}],
  ["test/language/function-code/10.4.3-1-12-s.js",{"sha256":"5cb5ee1d887fa5b617e9864a6d7949efd50a66ec7d2b0ee7777dcaf236894389","profile":"thisNestSloppy","kind":12,"probes":1}],
  ["test/language/function-code/10.4.3-1-12gs.js",{"sha256":"adfd9b85a0e2f7c2d4d4e9cff9e8f743cc1665a7cdffe568f893ac88988bcca5","profile":"thisNestSloppy","kind":12,"probes":0}],
  ["test/language/function-code/10.4.3-1-27-s.js",{"sha256":"1f84efed79ade390ea587804517956434e40c6bcce5b4dbbd98912bc4bf23d47","profile":"thisNestStrict","kind":27,"probes":1}],
  ["test/language/function-code/10.4.3-1-27gs.js",{"sha256":"42befdfa9fb1e78df861797e7c905bf0dbccdaa7070b1060b02e56515a0cc550","profile":"thisNestStrict","kind":27,"probes":0}],
  ["test/language/function-code/10.4.3-1-28-s.js",{"sha256":"97c8704f965fbca2af2997e6410079c97071dc832d57de535527f804d2e7e91e","profile":"thisNestStrict","kind":28,"probes":1}],
  ["test/language/function-code/10.4.3-1-28gs.js",{"sha256":"82b80c05b9251b6b4718fd64b425e89a22d13a4a9f263b30d40793de6abea0ce","profile":"thisNestStrict","kind":28,"probes":0}],
  ["test/language/function-code/10.4.3-1-29-s.js",{"sha256":"5cc9a0f9aa59578fe94d4638559a07ce863a5b68e7e552700ccdab46afaffb94","profile":"thisNestStrict","kind":29,"probes":1}],
  ["test/language/function-code/10.4.3-1-29gs.js",{"sha256":"b059db862ac0b4de8fe0d2fe64fb40f84062b2c59524289beb2fa7434686ac7a","profile":"thisNestStrict","kind":29,"probes":0}],
  ["test/language/function-code/10.4.3-1-30-s.js",{"sha256":"ef5e5049e3a3c2b95a48de498cdb2c7295ab5ca07ab149a3ad69db9f1af7064d","profile":"thisNestStrict","kind":30,"probes":1}],
  ["test/language/function-code/10.4.3-1-30gs.js",{"sha256":"a2abcd413b0b99104300e77497319214d01ae90b789d84232769748b86d80656","profile":"thisNestStrict","kind":30,"probes":0}],
  ["test/language/function-code/10.4.3-1-31-s.js",{"sha256":"63893e1cf04c7b7f0871265a18e0cd133cc45e6e296857c0582aa6508a471832","profile":"thisNestStrict","kind":31,"probes":1}],
  ["test/language/function-code/10.4.3-1-31gs.js",{"sha256":"5d9583f616e1fa00d99f66d155dde42146d2b5a315c72d5cdce2f6bd5c5f2ecf","profile":"thisNestStrict","kind":31,"probes":0}],
  ["test/language/function-code/10.4.3-1-32-s.js",{"sha256":"40ce34af3eb3ff1bbf96c93e678200543f27e1d95a5779031d274f9d483d6890","profile":"thisNestStrict","kind":32,"probes":1}],
  ["test/language/function-code/10.4.3-1-32gs.js",{"sha256":"36c6ce43332a5f0a1bf9503cecfa39cf2eca1f6d10b84c8053580646d6c2ea09","profile":"thisNestStrict","kind":32,"probes":0}],
  ["test/language/function-code/10.4.3-1-33-s.js",{"sha256":"531b7f3de79b10d28c45c175a6cb5206e74627ed97a19cba84a267f4715726a2","profile":"thisNestStrict","kind":33,"probes":2}],
  ["test/language/function-code/10.4.3-1-33gs.js",{"sha256":"14fa05ead43cb2137e98b801f17effcf6935fbde3f6c9798f6d09700289e1620","profile":"thisNestStrict","kind":33,"probes":0}],
  ["test/language/function-code/10.4.3-1-34-s.js",{"sha256":"686111399e52d82930f6c57b0adc5dd1c3905e73611e9ebc6bc13049fb712de1","profile":"thisNestStrict","kind":34,"probes":2}],
  ["test/language/function-code/10.4.3-1-34gs.js",{"sha256":"8e2c88fdebbaf73ea26686b0efddfc7ebdd6f1a8809d46aa60d12144e1def981","profile":"thisNestStrict","kind":34,"probes":0}],
  ["test/language/function-code/10.4.3-1-35-s.js",{"sha256":"f3c6157cbdbf145b24be5395122f13a60d97485f5dfbf8154fc2b32515004d59","profile":"thisNestStrict","kind":35,"probes":2}],
  ["test/language/function-code/10.4.3-1-35gs.js",{"sha256":"f7ced9da659db492977a45b740ef2b631792c66240cd3eccf781cb78a7a57eb1","profile":"thisNestStrict","kind":35,"probes":0}],
  ["test/language/function-code/10.4.3-1-36-s.js",{"sha256":"74d410343611a17e3f2e9e5cd7721fc367508d25f3fe8a071e6e83b86ee3cf25","profile":"thisNestSloppy","kind":36,"probes":1}],
  ["test/language/function-code/10.4.3-1-36gs.js",{"sha256":"486aa8be0f254639bf94e01d5399bf6ce4ce619bba853de33291695111789c74","profile":"thisNestSloppy","kind":36,"probes":0}],
  ["test/language/function-code/10.4.3-1-37-s.js",{"sha256":"c4e7df2d574e9c594822d22210bd9af9ad8e446b8b8a38300a417a1a1c7e068a","profile":"thisNestSloppy","kind":37,"probes":1}],
  ["test/language/function-code/10.4.3-1-37gs.js",{"sha256":"4fbdf1ba5da414db53601e0241778bd0fdea2baf260bfe159a4490ce756e3eb3","profile":"thisNestSloppy","kind":37,"probes":0}],
  ["test/language/function-code/10.4.3-1-38-s.js",{"sha256":"524e0be444b75276e6f9215ca786612d83962d493e5c514ac404685aaebd4c68","profile":"thisNestSloppy","kind":38,"probes":1}],
  ["test/language/function-code/10.4.3-1-38gs.js",{"sha256":"cf923138b78a8ef0d5e2236d1384155640d797d58daf99914c56584e457ad8ba","profile":"thisNestSloppy","kind":38,"probes":0}],
  ["test/language/function-code/10.4.3-1-39-s.js",{"sha256":"0d42537a119dbe21bffbc6fa97ee44a0700f3300a7d7ff5bdaacef1dd469dc4e","profile":"thisNestSloppy","kind":39,"probes":1}],
  ["test/language/function-code/10.4.3-1-39gs.js",{"sha256":"52a10d55e81e814ff833d583a9eec399e6906e0545acf523e6648678d7367dd3","profile":"thisNestSloppy","kind":39,"probes":0}],
  ["test/language/function-code/10.4.3-1-40-s.js",{"sha256":"65f94939c0c5d47d40884c466fb4488c9bda0b6f213e15776fef169b7278c1d2","profile":"thisNestSloppy","kind":40,"probes":1}],
  ["test/language/function-code/10.4.3-1-40gs.js",{"sha256":"17d5caaecd366f9abb2eb900bf85bc4998a3d2054926be93c46703af6ee11227","profile":"thisNestSloppy","kind":40,"probes":0}],
  ["test/language/function-code/10.4.3-1-41-s.js",{"sha256":"46afa10cb7168a02995c3a1ea939ab6ee37f924cfffc452998f0b46379facd9c","profile":"thisNestSloppy","kind":41,"probes":1}],
  ["test/language/function-code/10.4.3-1-41gs.js",{"sha256":"e2a93e025255211babc6f272d199b8c878cf8717c999e5bb3682dd49af74fab1","profile":"thisNestSloppy","kind":41,"probes":0}],
  ["test/language/function-code/10.4.3-1-42-s.js",{"sha256":"341af69183038645a70fe9a01617cb94aa6484200bff8a071c24d65389eba103","profile":"thisNestSloppy","kind":42,"probes":2}],
  ["test/language/function-code/10.4.3-1-42gs.js",{"sha256":"73781e06a8c0cbda889f59be31993b75542d9923bdc577fd01037e8583472a75","profile":"thisNestSloppy","kind":42,"probes":0}],
  ["test/language/function-code/10.4.3-1-43-s.js",{"sha256":"dd9eef01e6b88c1aecc855ed4cac19dd6941334f45ecb8f738f05e1b592ce5e0","profile":"thisNestSloppy","kind":43,"probes":2}],
  ["test/language/function-code/10.4.3-1-43gs.js",{"sha256":"1e14033fb73b393a6a1744649a5a13ce3a477632c26c7c5eb6c1900be6bac76e","profile":"thisNestSloppy","kind":43,"probes":0}],
  ["test/language/function-code/10.4.3-1-44-s.js",{"sha256":"255e0c87733e15365a926a11b384a705c21e6c13fca7b08589f6fdcbf6e9a96f","profile":"thisNestSloppy","kind":44,"probes":2}],
  ["test/language/function-code/10.4.3-1-44gs.js",{"sha256":"1d6288af7d7b876fe59ec5e59b2e0836f61d363fadd31d386fb325021049a3b8","profile":"thisNestSloppy","kind":44,"probes":0}],
  ["test/language/function-code/10.4.3-1-45-s.js",{"sha256":"393f52e26ed635328621aff136da619a939f868ac41f047b2eb40a7639076594","profile":"thisNestSloppy","kind":45,"probes":1}],
  ["test/language/function-code/10.4.3-1-45gs.js",{"sha256":"65a0a4628ae6a561c5e0f25aa12cf44a325f7a2e9963500803e464961eb8a126","profile":"thisNestSloppy","kind":45,"probes":0}],
  ["test/language/function-code/10.4.3-1-46-s.js",{"sha256":"415ffb5c11f37c742dc34697969c5294562f55ee7c1507b2490b7ba9e56c95a9","profile":"thisNestSloppy","kind":46,"probes":1}],
  ["test/language/function-code/10.4.3-1-46gs.js",{"sha256":"88e638ff91b0a46c9b2baf859036053b5d3b075ead990cfd7c9b12cd4b2b882e","profile":"thisNestSloppy","kind":46,"probes":0}],
  ["test/language/function-code/10.4.3-1-47-s.js",{"sha256":"f773c5e66319762f2b112741c6b645f78308e9f9048ce11c8b29a8deda5334cf","profile":"thisNestSloppy","kind":47,"probes":1}],
  ["test/language/function-code/10.4.3-1-47gs.js",{"sha256":"19fdba701e457283f13b6c87fb0717e6d9bfc82fb2b932e82b5ee168ecb63fb8","profile":"thisNestSloppy","kind":47,"probes":0}],
  ["test/language/function-code/10.4.3-1-48-s.js",{"sha256":"73dd9c525d2e47242900534b9d8ca42dc17c80682fd2591ffde09f1956dd63f7","profile":"thisNestSloppy","kind":48,"probes":1}],
  ["test/language/function-code/10.4.3-1-48gs.js",{"sha256":"66245299447579faabf23ed1971fb63d8eac3d13c53ce2d5dafd38101823d6dc","profile":"thisNestSloppy","kind":48,"probes":0}],
  ["test/language/function-code/10.4.3-1-49-s.js",{"sha256":"90c2c8075afd1dac221ab55d5b9e3ffc53349a47bf7b36b26261ded23c61a2c3","profile":"thisNestSloppy","kind":49,"probes":1}],
  ["test/language/function-code/10.4.3-1-49gs.js",{"sha256":"d6fbfcff6dff15d3f78e1e82bde985f244560b25b786505d1feda277ecbc8fe8","profile":"thisNestSloppy","kind":49,"probes":0}],
  ["test/language/function-code/10.4.3-1-50-s.js",{"sha256":"e196f069be6be20d4ea3f17d0e6e8869a53669c556cf2fe90d85059ecb480c91","profile":"thisNestSloppy","kind":50,"probes":1}],
  ["test/language/function-code/10.4.3-1-50gs.js",{"sha256":"129527b700e4d434b50ae6e96693759c854da80efa0e23a173bc0582ba87676c","profile":"thisNestSloppy","kind":50,"probes":0}],
  ["test/language/function-code/10.4.3-1-51-s.js",{"sha256":"186d3756698bc46f32ef12261cb1dd861c5dc01ee795f5b6c06de3153462763f","profile":"thisNestSloppy","kind":51,"probes":2}],
  ["test/language/function-code/10.4.3-1-51gs.js",{"sha256":"74e0c7a72f0e4ad2497b65efa94c9f117c5b64a7cc9d5f75621c071c60e27edd","profile":"thisNestSloppy","kind":51,"probes":0}],
  ["test/language/function-code/10.4.3-1-52-s.js",{"sha256":"d99dbe06528efa5c8ac25ebabde455ad92c07cc28a45bb09954ad9c70f57a7c7","profile":"thisNestSloppy","kind":52,"probes":2}],
  ["test/language/function-code/10.4.3-1-52gs.js",{"sha256":"70f0084050edf84b03899e9128e4aecffd59c78915e27f7593fdd9bb4691ef3d","profile":"thisNestSloppy","kind":52,"probes":0}],
  ["test/language/function-code/10.4.3-1-53-s.js",{"sha256":"d82f823202acc65cbb180cea87767cbbd9642a2eab3f6a9287b4c2fce3334b6a","profile":"thisNestSloppy","kind":53,"probes":2}],
  ["test/language/function-code/10.4.3-1-53gs.js",{"sha256":"3b6f0243fa751ff0d0fe75245409070894631d1759ad15ae1c1f646fc0901ff9","profile":"thisNestSloppy","kind":53,"probes":0}],
  ["test/language/function-code/10.4.3-1-7-s.js",{"sha256":"d88d64e4defd4bd01e2c9dffc6d1695ee28327b9b0c8d765bac2caa2077d3eee","profile":"thisNestStrict","kind":7,"probes":1}],
  ["test/language/function-code/10.4.3-1-7gs.js",{"sha256":"8fc84845e6ea3c981045e23ca212bd502ef879d68cf1f527c2f06548c0250d8d","profile":"thisNestStrict","kind":7,"probes":0}],
  ["test/language/function-code/10.4.3-1-8-s.js",{"sha256":"e05b389fce8e71fa4d067b795def444d56fc2b555f2fc064237c4a2ab945ccae","profile":"thisNestSloppy","kind":8,"probes":1}],
  ["test/language/function-code/10.4.3-1-8gs.js",{"sha256":"cc189c3dd8d36beaa1602f0457df883196eacd056a789c1f0338cd00cc12137b","profile":"thisNestSloppy","kind":8,"probes":0}],
  ["test/language/function-code/10.4.3-1-9-s.js",{"sha256":"cddcbcef5176d95688a17603d2128045e32b29e61902a1b979bbd3feea99fdad","profile":"thisNestStrict","kind":9,"probes":1}],
  ["test/language/function-code/10.4.3-1-9gs.js",{"sha256":"bd2cd2bdc3ff067e6329f3356f7a566ba45580fea124c3a05f29bb6ec04e62db","profile":"thisNestStrict","kind":9,"probes":0}],
]);

const profiles = new Map([
  ["thisNestSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["thisNestStrict",{flags:["onlyStrict"],modes:["strict"]}]
]);
export const {verifyEval,requireSource} = pinned(cases,profiles);

function ordinary(path,ctx,name,fnProto,objectProto) {
  const f = ctx[name];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,name,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.equal(mode,spec.profile === "thisNestStrict" ? "strict" : "sloppy",path);
  const fn = ctx.Function.prototype, base = ctx.Object.prototype, root = ctx.globalThis;
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  for (const name of ["global","f","f1"]) assert.equal(name in ctx,false,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    const n = spec.kind;
    const rowIndex = (n-27)%9;
    if (n >= 45) expectData(path,ctx,"global",root,true,true,false);
    else assert.equal("global" in ctx,false,path);
    if (n <= 10) ordinary(path,ctx,"f",fn,base);
    else assert.equal("f" in ctx,false,path);
    if (n >= 27 && rowIndex < 6) ordinary(path,ctx,"f1",fn,base);
    else assert.equal("f1" in ctx,false,path);
    if (spec.probes === 1) {
      if (n >= 27) probes.truth("f1() !== true");
      else if (n <= 10) probes.same("undefined","f()");
      else probes.same("undefined");
    }
    if (spec.probes === 2) {
      if (rowIndex === 8) probes.same("undefined");
      else probes.same("undefined","f()");
      if (n >= 45) probes.same(root,"this");
      else probes.same("undefined","typeof this");
    }
    probes.finish(spec.probes);
  };
}

export const thisNestStrict = makeObserver(select(cases,"thisNestStrict"),monitor);
export const thisNestSloppy = makeObserver(select(cases,"thisNestSloppy"),monitor);
