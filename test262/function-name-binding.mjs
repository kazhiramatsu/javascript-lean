import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { sha256 } from "./inventory.mjs";

const path = "test/staging/sm/Function/function-name-binding.js";
const profile = "functionNameBinding";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"9d9cd3f9076ae35c179ae4a6b13f4f8e981137ff552b500591362312ee213ac5"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:[], modes:["sloppy","strict"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// Digests of argument strings in direct-call order. Leave the eval
// reference untouched. Only the pinned original Script evaluates them.
const manifest = [
  "6a9eeb92c9725dbb5d5491180771f9403cecfffa3260cf57fcf53e71fd9deb0f",
  "729533391d8e4b83c778875310c4f25342f031f247eec17e93bdae344d036184",
  "24d354e349bc7c4896528daa437cddeb80e89aa09134c2c2b6239880ee5d46ae",
  "5dedf02ba4446494454193191d82088ef1aeff36ad9ff4b629ad380c0830a770",
  "5407f08cedc18258269d861ea2d4cc5b6e58acbd429c70bb7b08339e69a8d7e0",
  "7558ac4e91ade6062a764430cce919692294dd901f014e859459a7abbb035e34",
  "7c88303e824215723d1e5d2e282d93144003497a3f4286e144fbb786df950624",
  "bec32c7d88c6a7ad5b394627339cd972ce7f5aa2b06c12d7f77bf854a301eed5",
  "c66df6803fc82aded9204cd61daba58c70ec7d47f5046fdb327a9a938f6f46b5",
  "cb2df1cab8f52c9ab7a76f0596cac8013f86b573aecc4e76c47e23199677f08e",
  "3c5e9b5b180cc29c80b4517a88d0531cda531cc3c85594febe5f00373d120ce6",
  "e725eb457834af7d7bb29bad0f15d253618370d45b55d9884c434b6aa0d23dbd",
  "4c1b568380605572dd90e19156af89648e8defb03baaf413b750436f3a993abb",
  "f6f89c79b56eb1c543fceeb4433e86d80784d7c4f5ec5d3d1278aa7a76ac8209",
  "0490e88bdef723a2b8ab8bebdc2c724f5133539f4a1e585ebaef6e9735aaa0f4",
  "5fb9fb8dd2964c949dc05213db00eb6c79f761c5a53b44a8a6f6c748e66de8b2",
  "3f8934b7e020ef950278703e53c57a5b8bb9efb6dfde53ad652c0ec83c813b8a",
  "cce46aee896d97db14714afab31c3b843138a1dabe561ba80b7e39592342149c",
  "d9898d8babbc72381b3bc3325800a158829c7a1575b7be77e2680d2e7978e579",
  "851e9e1d2cbbac0e370ff03cf474b3651c83c03a6ae006ad4f22b1b33a247813",
  "1a8f6d81dd4a239b40607aa7cfff8441dee8ca64190329fba3874807334300c7",
  "5c83197be962afb15c0a0805c370575ac6753de5b51661bebfd6dd886b76b036",
  "f7d821336ead993ad80797f5925da59c3aeddf726572d9ae57c0e95818ae176c",
  "c4e4a20c4847585109efcecf2105296b631d8bb85b5fe912e32ea4749835d5b2",
  "2162ea36d0b83f9d101aa5469ea5bbec1f4c535ac7d27c1a4ac6ebf9d68eddc6",
  "b9614b11faf20d56d87691ce798bdd589e0e25da98fb8508d56de9c0401f35ca",
  "159fb92a9f305d0487a842d45aa14d87d8583aa547463ddb012872e3a5afee04",
  "2a2086ebca1a4f0aa1d086f228d172a71c0a33948b37f81326bc286a391d72ce",
  "ec82636da65612c3d49d0f5d0b1979987527942092a463a47dc8763a9ffdfa95",
  "087db3e5c5fcf6a634dcf78ef8fbfc5248729a4621d29739d33a3121c30dfbe2",
  "ef3d48f88e93a8da1c82cdd9f515d6758a4e2a6b41df5132c6df76f28a587eb0",
  "7d102887cd70e0ffac0535f49dbd30bd506bbb92a384a223b7a4baf327bb6baf",
  "61cb4aac26ff7ff8492be150310a13f2ec9b2e8a06247dfe0ddb8276fb8a8a0a",
  "b88c078af65411a39f166f5b729c581475faf95ee696fdbd6c309fc2402eda61",
  "385b30d92ff100c4546009fd2142677b86a8d12a911484797f7295a43713b113",
  "17a92c64a6d6840508ebf970b187e93c1cd9bc01a8918a7be7a3988cfb7c0987",
  "3c284332b92c67e345355f37abc635c4d643b35940084d9340b779b557ccb99e",
  "43dc34906c24d1dc817d4f69281dff5b2e5e16c0a1492c69373dd9df502fc90f",
  "63a7179bb88851ed8c7214f61ef83dd1af69e84d266aa85f4ffd6a13dc6e624b",
  "7e8230e56d9a6cf116a11e9ccc1d0308e3f65beeadfa27a78f03a4fefa3fbae7",
  "488de083d1cebd65748540ae93b68b035add3df12954c34de7c4f8e96569888a",
  "26067061373737755d895a49f3c9667cc904cbac9a46c1ba2641f4ab7564fe9c",
  "3660965f510afc57e150eca09c75928555634562c9d8b71d88770b5d94c4f693",
  "a5575a364734b6e45a175df02799fd93d9fffc48025f6c734d3a25265ee2300e",
  "a9b1081c0497afa5eecaa438dab2473662db0575cf2f26e58e5b7ae284801321",
  "809e008549752d185b73dbe0fb765889685d92444c90f687295f9cab4b6131bc",
  "5adba053625f2ff8d7ca5dcad4c2fb1ad6bac57dbbf0a7c7ffe10b3cb7d8d09d",
  "146c0f8c72a20e39c90855da376819278c32aa82d9ef5b48991f02a6230c13a9",
  "be2097fcb9783cc10fa2b8f6fe59d10cd48e4365e3a6007401380bdbf4cdf3e3",
  "5a08507f70b0af0d387a1ef28a4bfe653dc220ebab3ef0bae79e8144a67a75fc"
];
const expected = ["prop1","prop1","named","named","prop1","prop1","named","named","prop1","prop1","named","named","prop1","prop1","prop1","prop1","prop1","prop1","named","named","elem1","elem1","named","named","elem1","elem1","named","named","elem1","elem1","named","named","elem1","elem1","elem1","elem1","elem1","elem1","named","named","param1","named","param1","named","param1","named","param1","param1","param1","named"];
const table = [["function() {}",false],["function named() {}",true],["function*() {}",false],["function* named() {}",true],["async function() {}",false],["async function named() {}",true],["() => {}",false],["async () => {}",false],["class {}",false],["class named {}",true]];
const sites = [[0,1],[2,3],[4]];
const locals = ["prop1","elem1","param1","f"];

function verifyPlan(source) {
  const rows = [...source.matchAll(/\["([^"]*)", (true|false)\]/g)].map(
    ([,s,b]) => [s,b === "true"]);
  assert.deepEqual(rows,table,path);
  const templates = [...source.matchAll(/eval\(\x60([^\x60]*)\x60\)/g)].map(([,s]) => s);
  assert.equal(templates.length,sites.flat().length,path);
  const actual = sites.flatMap(group => rows.flatMap(([expression]) => group.map(site => {
    const parts = templates[site].split("$"+"{expr}");
    assert.equal(parts.length,2,path);
    return sha256(parts[0]+expression+parts[1]);
  })));
  assert.deepEqual(actual,manifest,path);
}

export const functionNameBinding = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  verifyPlan(source);
  const direct = ctx.eval;
  for (const name of locals) assert.equal(name in ctx,false,path);
  const finish = sameChecks(ctx,path,expected.map(x => [x,x]));
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.deepEqual(Array.from(ctx.exprs,pair => Array.from(pair)),table,path);
    assert.equal(ctx.expr,table.at(-1)[0],path);
    assert.equal(ctx.named,table.at(-1)[1],path);
    for (const name of locals) assert.equal(name in ctx,false,path);
  };
});
