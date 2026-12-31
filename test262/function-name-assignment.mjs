import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { sha256 } from "./inventory.mjs";

const path = "test/staging/sm/Function/function-name-assignment.js";
const profile = "functionNameAssignment";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"e78c929da6b8968392f432c8b5c16e04c99285082a693c17c41ff20925421434"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:["noStrict"], modes:["sloppy"], includes:[]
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
  "41f8e9d837e6cc1ce7494eccc3991c59766d6bdd43b83c6c51789fd793e92f4a",
  "05a331bee9f3394011413b94e8eb1cb232327b75dc97e8b5185d2f070813a471",
  "13c351e0082ca1957cf9600606e6e020475f6fcadef1ad389acaa7080b45f5c1",
  "90fe6d76ac0f7c1bf6611ef019a47f30086aad37f54ebe372ce141382846bc51",
  "0093de2be8ae2dd13233d3f580d39cfc4d54199e353e7e82185686fe79f46e5c",
  "93fececafe027f0f32475732eeaf3bbb648564456481667eed03846cbadac914",
  "3d1dbd558344572761fbd0d024864c02f70b66061db65c96ba4faa3a85bcc2fc",
  "3bb91cfcfccfaa34b47f8ce4a743cba436c3c787a6e364541c383db73f931a7b",
  "845eac9573b47588fafe45ffb460e0f423308b5ea0151596f35d46518bd0e8f4",
  "464d877fe25539711ab1c0a6a1eae39bcce9d66e040e5e81cb2556162b299844",
  "9f180aa7627e16a7375e636576149dcffb19a48a8e121efc4b7b41538886df78",
  "6b20e6dfafeabe521332f0d4444efa205b14b2d3aef26bcfe07ad7bca202fd20",
  "4e88a4ed207c33061bac8828a1bfdbbdcb84c54fc48c811e45f6c7b363848056",
  "ae1bb8c2d3195a4c45b0961cd2af024847891ad9829bcaf920305a7b70478dbf",
  "ca98bb1c87ae98d87c167d86bea9927b29dedf25691b32527fc9769962036e5c",
  "3c9a03bb05283195fd19faed057dff1c89d35bc2d8fd72a12a657e7a4167d5cd",
  "76ec5d86e615004d213351203ddb67e8e0263ce11bd2dee4a79b7bc3a7c0cfbb",
  "61123aed93a5dcfecfcd9e85de3e522d55d88767d496d312673fcde2e8010479",
  "21ecc66f022068cf6aefc7f2334c4bd14ea0902ac4a16a808bfbdefd32d7c8dc",
  "a40fb9b5ed0473efed72a1b0209508f7fd6630d9b225bb60e3798cacc6f5c027",
  "60996469e1f36b8a531a22efae366578925af2a532dc7f0b2f5c7ec8a3491941",
  "05f2ec5d09fdccf1cab8e9af4d4ea2d213573a76a48c04e555c368f835862e16",
  "a6d8a7c5927ba95aebb4d9d813cfe35e8406ced439336cc9311f66707a5fdf5c",
  "9f083f3a854412f352151a12a0f08678b4eec4a2f1fc2d98cd4cb062c0ffa127",
  "74d2db7e79e0f0f64a9367c8733236cccb8bbf11dbb6cc3ceff0d8d05966bce5",
  "b60187920c4cb9ec2e184b6a7b70a27bc23cfeeaf0b13b917b135e7ee2a45942",
  "2d5da23311116c5cee841a6c8f313e1fb0eb3a79328ce74339ab8bcd468262f2",
  "c8cbc639c10af0ff951a19807d5204885f9b2533e29be87a7bafe1f6da56eee8",
  "9d3e4ee5e7caca71e0a01e8c438742494a349cdbe56a9d5d6691b51189232960",
  "caef2fc23b75452c0cb7661175b90ab675281de992926dd7086c50eb269aee23",
  "9fb9bb83bcab9218da3a9a1c985818a6951f18522649719fb6cb8368ae725bfd",
  "8f638cd1143112831d20e2d5fde086cae0d1dea52a2c163b71e50e306336238e",
  "c98cae1251fc286c4f95ccd27300e994a24a547f3f56dbcc2d000ea38f802fb4",
  "a22e1ae0bf409fbb29092c1f29af6255f8a015b71cc3c2280f4654ae76c5849e",
  "ac41ee6177242018dd49a4babdf4577d9defe14a78bee7730eb41c64a1f8bb02",
  "126961dc59b126121255ebb38a2752df96fbe8cda8ef35387a1a81d2b94b17a5",
  "ec302629cce4d50132d7b4f1da77d9e49d344ec37681007c5c092e282f811aa7",
  "7dae2c635e1c1f941ed3326cd7e40c2ddbe533308705b7bf11e1a4b5110f048a",
  "345f58c79b8038ee41dfdd39db7e85c06cfdcd8db2446b387c8cca64af6c8a09",
  "f0e6ae3c9f94011f21748dcb384c86ad0bd8613bb58c9aef444351e29b1a93fa",
  "4e0ef0766c2e3eb1d43380df85e399acb7449ae1f434668142aee6e01b49e485",
  "eab2826151218339f5990f1c78cb6b38b7c23dad6cbfe5037b7f61283e3cf4ce",
  "cad894525f14218cac86514b132c39f88540dc3a35ad5df5bef6157a171f9d70",
  "48b10e64c631fd759537fcd4d3d8f579c04ee6d8e57de7d8de5b4fd5063165fa",
  "95cac83c360032b7eb2e84dcc23679714e956107ef4b3d5e66816174c3790164",
  "dd5cc1405ba1eca593da8d8b82c6bbff026490cefefa24c4f324b5c1865c8809",
  "0975de3ffba1bc35b3bb0a81a2a3048bd0d4d3193736573ae087501beb04a749",
  "75251def455f9c6c56b386434b84f7f1ddb9bd77e583ea833953e3cf6ff2648d",
  "d8996cdf6cd991bd191ebfa33c123420f91b093065cda1952d932172aa9e7463",
  "8217b56650ae7ac8721c37e05ab7435f4861306a655a17165948d350d332c576",
  "8780dadbf2c52e0b0a11eb2bb4c05f6a3f858cd746ac29ddcdaeae85f8ade224",
  "121a1daf9b680f65b4de05f3fc6b2062688dbaaaeb070b1a0f1bb887674054ab",
  "fc946c7492e75fa6be5a2f42dab7fd06417b634ad5a3327b131b91f29ba166df",
  "05e495df1c60dd0ab6004aec383288eda4a19fdbc648badf6609f655e74c0408",
  "c51540318e5027d50dd02097c89cea88d1304348287d522baeed3a710145f268",
  "14b51c1bf0afda565c2168063b794a68858e07eaeef0f56c3616f6511582e082",
  "096477a5cbd88418d07ad9b816b38fb00e50735f3ebbe958c490bf433d6189ea",
  "17a0beff9527fc23cbbcfe5c2680156d03851db5f37346a513e2361b4ae6b402",
  "0cec8610946ae8cb93f3f4210785c97a8c5abfc9280d3e0063b0f9af76899ed9",
  "c8c8f3e3f453a2e48911932b6f94890d79d79c791593c69bc3e6069b3b26a53b",
  "216e03f60e6b10c5804ecb24ad6106ef77ef38f3b282d435ffe797cdf45c07a5",
  "06109d57e36625334e0d9dc1ed695b4548be744e96d7098d18d4db858e566c8a",
  "267a91b3f694d00202bbcfde98b77c1be71dacd8c866e088de7a4e5283e7e17f",
  "ed6cd5d72f6be6f22925a754a430a2d62ff5413f6f8b658c4676cfdc8d5ee1f4",
  "19990c02368647f6a6d33ea2db5ec8eb1e7484bf0215d410c12288e706448638",
  "62783b7845cfb0806a9b1b5e69b030e9d02fde64e40e62aae13897e9546f6ede",
  "230e5547ca7dda0271ee95b272d063532edc1584c6bf0ec65e29cb0b7d862a1a",
  "b7e9ea4fd976d2bd27786769ab89891da0181add66edc64fc5529ee1c8008b0c",
  "f5962d07748afbf9c533044f12df9d518a44963c3e1eaee3db97ada36f02bc68",
  "3f55cc5810d184523015fb7ac3aa5d11bca0261d5011005b3e3015a7dd01835e"
];
const expected = ["assignment","globalVar","dynamic","namedLambda","namedLambda","param1","param1","param2","nextedLexical1","nextedLexical2","","","","","","","named","named","named","namedLambda","named","named","named","named","named","named","named","named","named","named","named","named","assignment","globalVar","dynamic","namedLambda","namedLambda","param1","param1","param2","nextedLexical1","nextedLexical2","","","","","","","named","named","named","namedLambda","named","named","named","named","named","named","named","named","named","named","named","named","assignment","globalVar","dynamic","namedLambda","namedLambda","param1","param1","param2","nextedLexical1","nextedLexical2","","","","","","","named","named","named","namedLambda","named","named","named","named","named","named","named","named","named","named","named","named","assignment","globalVar","dynamic","namedLambda","namedLambda","param1","param1","param2","nextedLexical1","nextedLexical2","","","","","","","assignment","globalVar","dynamic","namedLambda","namedLambda","param1","param1","param2","nextedLexical1","nextedLexical2","","","","","","","assignment","globalVar","dynamic","namedLambda","namedLambda","param1","param1","param2","nextedLexical1","nextedLexical2","","","","","","","named","named","named","namedLambda","named","named","named","named","named","named","named","named","named","named","named","named","varDecl","named","varDecl","named","varDecl","named","varDecl","varDecl","varDecl","named","lexical","constLexical","named","named","lexical","constLexical","named","named","lexical","constLexical","named","named","lexical","constLexical","lexical","constLexical","lexical","constLexical","named","named"];
const table = [["function() {}",false],["function named() {}",true],["function*() {}",false],["function* named() {}",true],["async function() {}",false],["async function named() {}",true],["() => {}",false],["async () => {}",false],["class {}",false],["class named {}",true]];
const sites = [9,1,1,1,2,1,1,2];
const locals = ["assignment","obj","dynamic","namedLambda","assignedToNamedLambda","param1","param2","nextedLexical1","nextedLexical2","inParen","tmp","a","varDecl","lexical","constLexical"];

function verifyPlan(source) {
  const rows = [...source.matchAll(/\["([^"]*)", (true|false)\]/g)].map(
    ([,s,b]) => [s,b === "true"]);
  assert.deepEqual(rows,table,path);
  const templates = [...source.matchAll(/eval\(\x60([^\x60]*)\x60\)/g)].map(([,s]) => s);
  assert.equal(templates.length,sites.length,path);
  const actual = [];
  function one(site,expr) {
    const parts = templates[site].split("$"+"{expr}");
    assert.equal(parts.length,sites[site]+1,path);
    actual.push(sha256(parts.join(expr)));
  }
  for (const [expr] of rows) {
    for (const site of [0,1,expr.includes("=>") ? 3 : 2,4,5]) one(site,expr);
  }
  for (const [expr] of rows) one(6,expr);
  for (const [expr] of rows) one(7,expr);
  assert.deepEqual(actual,manifest,path);
}

export const functionNameAssignment = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  verifyPlan(source);
  const direct = ctx.eval;
  for (const name of locals) assert.equal(name in ctx,false,path);
  assert.equal("globalVar" in ctx,false,path);
  const finish = sameChecks(ctx,path,expected.map(x => [x,x]));
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.equal(Object.hasOwn(ctx,"globalVar"),true,path);
    assert.equal(typeof ctx.globalVar,"function",path);
    assert.equal(ctx.globalVar.name,"named",path);
    const symbols = [ctx.fooSymbol,ctx.emptySymbol,ctx.undefSymbol];
    assert.equal(symbols.every(x=>typeof x==="symbol"),true,path);
    assert.equal(new Set(symbols).size,3,path);
    assert.deepEqual(symbols.map(s=>s.description),["foo","",undefined],path);
    assert.deepEqual(Array.from(ctx.exprs,pair => Array.from(pair)),table,path);
    assert.equal(ctx.expr,table.at(-1)[0],path);
    assert.equal(ctx.named,table.at(-1)[1],path);
    for (const name of locals) assert.equal(name in ctx,false,path);
  };
});
