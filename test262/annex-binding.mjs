import { alternate, expectData, ordinary } from "./annex-eval-common.mjs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-init.js",{"sha256":"2f0606d40d8dd849ccc0ed9391fc9fdcdff4099bcad1429e57f5e0b3288ad14d","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-no-skip-param.js",{"sha256":"830c1e5b903257bd82b0cc6b033f02b30853c31f4b68b3f9a433ebdd430bea70","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-no-skip-try.js",{"sha256":"7cfec32474772615e7b6863e807a14c139b7338b1f11bc5ed20c59d2dcbeca02","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-block-decl-eval-func-skip-early-err.js",{"sha256":"cc93c9d6130a2ef307a665a6b0a7d6b26f3a72462ac269a0728742ced60b65f0","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-init.js",{"sha256":"651d3a4dc6f9a97cd6ad51d136d2ff11cd23979881a0a81bd008a4c893f054af","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-no-skip-param.js",{"sha256":"3ecf6a685f84c01557a022d9145ef063631950b5ad3c9353032485ab9d0deab8","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-no-skip-try.js",{"sha256":"1d39df53f3c531884833133893f81b7b28478e2a078688e8c48c5e4406952513","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-a-eval-func-skip-early-err.js",{"sha256":"7f4b3e15041041cb7a5c6b55fa2e3c89cd66aaf9d077e39e645550c2c11649e4","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-init.js",{"sha256":"899b4e0d9b89e6e9dcb8ae52017852a892a89435771b09fe9c0ea5aced03a7b3","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-no-skip-param.js",{"sha256":"153ed093090a0c661e0b7ae8166b4eaed650f8a8312b46f40e9707044941b9a3","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-no-skip-try.js",{"sha256":"a09c7a04a83c1336e351a7d739089ea2894c56d73ead198b943e30ae3c212c60","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-decl-b-eval-func-skip-early-err.js",{"sha256":"166176f8c156873267b67e77759a411a1c738dc154ce1c505350e0cfadff752c","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-init.js",{"sha256":"22595266f34ab25d09e3c6566014ca39271f4941fbc26e76f4d1f957ff012a7a","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-no-skip-param.js",{"sha256":"20f7558c08115feb172494751896309ff21ac1a8913cb8f417ad6050cd6b8640","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-no-skip-try.js",{"sha256":"d404d10d681d30ce70c21f3c3d1de43a9c2be33fb5423cdf0f8b4892c82588cd","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-else-stmt-eval-func-skip-early-err.js",{"sha256":"23334749da3c79c9c24a7cbc53f83d85761d4538ee55b973f7e0bc35aef614a1","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-init.js",{"sha256":"57d405de23fe126cacd17baed67d187e295bccc919ff3f2bd7348bc1f232353c","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-no-skip-param.js",{"sha256":"75bf212e94aa9537da1da7a80086405c9e6513a8c572f30c4306a2e9beeca387","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-no-skip-try.js",{"sha256":"e69ddd3167a96787816f8863ab7ba26e268fb0bbda4f6a77b8d1414c56baa0c3","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-decl-no-else-eval-func-skip-early-err.js",{"sha256":"4db7b9babba1cfa8ad1b96e0c4aa1fb4abc67ebff18799898e05187c009bbdb8","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-init.js",{"sha256":"742f73925145a98a2c85a4bef29c9afd5d7f9bedf0764d5b59d2d07e799a5ee0","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-no-skip-param.js",{"sha256":"17c10eecb0ad057e67d08e12cc9668fd0540e56619233667d18c3ccf3fd364aa","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-no-skip-try.js",{"sha256":"fedf54f867a020dd89f99fbb6e32d6567a1c7199ed510f41a996246f6b9b0880","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-if-stmt-else-decl-eval-func-skip-early-err.js",{"sha256":"dac0edca270b8cc4ecedb4ed1b8a7d829e82ee0df923f54ec279c4667a4c92a8","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-init.js",{"sha256":"562348f97652e8b7db7b68b0c14172313ba54a7fcd5236578dd9b0efb6db5c17","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-no-skip-param.js",{"sha256":"bfd9bfb16c50685309a86f5eca13ce8c8636dfed76a2970efbdaf85bcd4032ba","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-no-skip-try.js",{"sha256":"332b9cad54e46f78c8adb0f345deb9a64657cc7a4e50cc1022dcd01fbfec67cb","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-case-eval-func-skip-early-err.js",{"sha256":"e88d6ad3031fce65f161de302d26802469efd934a2b46803a4710f71c1f2f0ea","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-init.js",{"sha256":"99aa82dd84463474427c9e945c0e5d15123502892400f910ab6964c6c084f5da","kind":"init","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-no-skip-param.js",{"sha256":"1b5dc04dde0cad6a9edda5716f9bbdbeb3b2a89ca12d71c0b04fd60a6692825c","kind":"no-skip-param","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-no-skip-try.js",{"sha256":"dd696d6e00c5da25c532fecbd1d34fe0ea1decf1e2e07fe64042796b7df3883d","kind":"no-skip-try","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/func-switch-dflt-eval-func-skip-early-err.js",{"sha256":"31ec61073532792426c84e6bca818a223af863c885621a7b8dac4b6122b693b4","kind":"skip-early-err","caller":true,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-no-skip-try.js",{"sha256":"96a787a8ae5abbcd7b6652f784872283c923d6b9ed978c07f1cd62588281c4e8","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-block-decl-eval-global-skip-early-err.js",{"sha256":"75c6451a0b10443ce05aa7a92033ba08482e53208f49f87d517ac275dd02680a","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-no-skip-try.js",{"sha256":"cdf9794768a1678dd9bbcb1c450d637df4fb6212c07c12017678a6241f40a8b9","kind":"no-skip-try","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-a-eval-global-skip-early-err.js",{"sha256":"2b7c06ff510b8d26c767232c0b2c2f918dcd1ad853f6014bfc675f5634d8db4f","kind":"skip-early-err","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-no-skip-try.js",{"sha256":"7360ea883957f073846a068172fda4a936cf901d0968553322c3a2ae90659459","kind":"no-skip-try","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-decl-b-eval-global-skip-early-err.js",{"sha256":"2aa15a1077beaa62acc1fe60090612badf04a0e7723412396d6201c5e104890a","kind":"skip-early-err","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-no-skip-try.js",{"sha256":"c3fcb64a65b12792c598c0ed50b6f68b77e9e69844bf2cfdea90be0e03fb1d11","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-else-stmt-eval-global-skip-early-err.js",{"sha256":"ac8d168b5a7e499465c08a82f9ba3fcd0b6226966575c24ff886eded9f87d72d","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-no-skip-try.js",{"sha256":"cbbd6eb710ed0ed93d9613ec81a937968b288af4b5a7e5c8723467aa4f969f23","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-decl-no-else-eval-global-skip-early-err.js",{"sha256":"5a5ad14f84ebe8b6eb98794ad375e4cf101ec204e54ac66b97b475ebb9ba9fc0","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-no-skip-try.js",{"sha256":"4f31853447daefe3ef87d0f2b12a81e726c481109c0611af263d50ee5cd0b908","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-if-stmt-else-decl-eval-global-skip-early-err.js",{"sha256":"4c1728c6bd0f855c147f8519f7004e38bed6b73f32d6db600585f39ac549be7d","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-no-skip-try.js",{"sha256":"eacfae97d9a797a4a04355b6f5d65edd91e5f1de4818d8c0cb52f17c4eed3240","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-case-eval-global-skip-early-err.js",{"sha256":"f7c3911a618ad880594d7f65ca5d2ec891c65571098d89464f34a034e6002b11","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-no-skip-try.js",{"sha256":"0d128debcd797d13c03a5cd1abb8318322114023a611c4dfb7fd2fb585f23ac7","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/direct/global-switch-dflt-eval-global-skip-early-err.js",{"sha256":"e1fe7b8e9d5af5e0552a0c5a86e2657c62fc2d78db6f59cc24184eb3fc9f6a34","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-no-skip-try.js",{"sha256":"757b4b32411794abf302fcd89a9e745ca06efd79fec6333308dcfc9baaf462ae","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-block-decl-eval-global-skip-early-err.js",{"sha256":"a692e8aa1a8542490b785d6eda2e537553dc5527fec611d7506ca69f4fd6dd31","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-no-skip-try.js",{"sha256":"bfc7b291fbb7810f87b0242aee34885531d6913e85f24438a82455bdc9b301ca","kind":"no-skip-try","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-a-eval-global-skip-early-err.js",{"sha256":"cf95145225cfb6dbdc5f1791267fa298e7190e975d97b1f34684064a155f37a6","kind":"skip-early-err","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-no-skip-try.js",{"sha256":"2f7bbfd3a5f2e860ec9956a54269db083d78e47e97d5e7dcbe88f20571920eff","kind":"no-skip-try","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-decl-b-eval-global-skip-early-err.js",{"sha256":"8217c4c3318be8cfef6aa68dd70d6bd7c603a072a14a388bbf92be42bac2fff3","kind":"skip-early-err","caller":false,"alternate":true}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-no-skip-try.js",{"sha256":"3e50b33dff8e9c251bf6ab6c768386f156c7832d2640ab2d3cc0e24e0708ac04","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-else-stmt-eval-global-skip-early-err.js",{"sha256":"bb84cf61b732a866d35dfb20d0728736b92129c50bb33e3822e5e41cf5bdb6f2","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-no-skip-try.js",{"sha256":"2a8ed7a64aed8a32f84fab419cfae6b7a50fd7e7a0e8160a66bca1cf014265fb","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-decl-no-else-eval-global-skip-early-err.js",{"sha256":"a2dfa7f659ef9a30b8871eb60833efc909cd9192c0c9ffc4073171ac92651d92","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-no-skip-try.js",{"sha256":"7df999327fe22116830cb3919f8bd6182222ee8b2ebe12a4564c2742a9b656b3","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-if-stmt-else-decl-eval-global-skip-early-err.js",{"sha256":"ddc297bed64baccc0c82ce9d2affdaf6965568ef6a3c1e8cc6468a03a7578260","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-no-skip-try.js",{"sha256":"44a86486a6f8165e5d30ac01cec15ef15a93a424592038b1bdab53e46f5cce95","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-case-eval-global-skip-early-err.js",{"sha256":"19f8ee7f7772d71819fdd55414be9c37104dde7280a3986ba5f7525b6dfa92fa","kind":"skip-early-err","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-no-skip-try.js",{"sha256":"deeab78ffc4e46a3e50b04fe89cc794ca2b916e936e0c0a1162b491fc5e769ed","kind":"no-skip-try","caller":false,"alternate":false}],
  ["test/annexB/language/eval-code/indirect/global-switch-dflt-eval-global-skip-early-err.js",{"sha256":"df8656384e82f253b3c67aa7bec772a306b0dccba015d81a042289c24419422c","kind":"skip-early-err","caller":false,"alternate":false}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakSet();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "annexBinding" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,["generated","noStrict"]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "annexBinding") return false;
  assert.ok(permitsEval(row,profile),row.path);
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
  }
  checked.add(row);
  return true;
}


const notReset = "binding is not initialized to `undefined`";
const observations = new Map([
  ["skip-early-err",[
    [123,123,notReset],
    [123,123,"value is not updated following evaluation"]
  ]],
  ["no-skip-param",[
    [123,123,notReset],
    ["function","function","value is updated following evaluation"]
  ]],
  ["no-skip-try",[
    [undefined,undefined,"Initialized binding created prior to evaluation"],
    ["function","function","binding value is updated following evaluation"],
    [123,123]
  ]],
  ["init",[
    [undefined,undefined,"binding is initialized to `undefined`"],
    [123,123,"binding is mutable"]
  ]],
]);
const slots = ["init","changed","after"];

export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.ok(checked.has(row) && permitsEval(row,"annexBinding"),path);
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objectProto = ctx.Object.prototype;
  const err = ctx.ReferenceError, proto = err.prototype;
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,observations.get(spec.kind));
  bindings(ctx,path,slots,new Map());
  assert.equal("f" in ctx,false,path);
  assert.equal("_f" in ctx,false,path);
  let throws = 0, calls = 0, errors = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(spec.kind,"init",path);
      complete();
      assert.equal(++throws,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],err,path);
      assert.equal(args[2],"global binding is not created",path);
      const callback = new Proxy(args[1],{
        apply(cb,receiver,params) {
          assert.equal(++calls,1,path);
          assert.equal(params.length,0,path);
          try {
            return Reflect.apply(cb,receiver,params);
          } catch (e) {
            assert.equal(++errors,1,path);
            assert.equal(e.constructor,err,path);
            assert.equal(Object.getPrototypeOf(e),proto,path);
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[err,callback,args[2]]);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluator,path);
    const count = Number(spec.kind === "init");
    for (const n of [throws,calls,errors]) assert.equal(n,count,path);
    const captures = new Map();
    if (spec.kind === "init") {
      captures.set("init",undefined);
      captures.set("changed",123);
    } else if (spec.kind === "no-skip-param") {
      captures.set("init",123);
      captures.set("after",ctx.after);
      ordinary(path,ctx.after,fnProto,objectProto);
    } else if (spec.caller && spec.kind === "skip-early-err") {
      captures.set("init",123);
      captures.set("after",123);
    }
    bindings(ctx,path,slots,captures);
    const global = !spec.caller && spec.kind === "no-skip-try";
    assert.equal("f" in ctx,global,path);
    if (global) {
      expectData(path,ctx,"f",ctx.f,true,true,true);
      ordinary(path,ctx.f,fnProto,objectProto);
    }
    alternate(path,ctx,spec.alternate);
  };
});
