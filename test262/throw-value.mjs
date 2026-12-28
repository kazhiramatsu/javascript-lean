import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/throw/S12.13_A1.js",{"sha256":"d41a356e557e894ecdd0f0b17eee86789392ff38d98dfcd0c76346216ff1b84c","kind":"flag","probes":2}],
  ["test/language/statements/throw/S12.13_A2_T1.js",{"sha256":"f6bb95d362a25acacbd5da59ea6490286690bc71d1a237e2315e544fe899dc07","kind":"undefined","probes":1}],
  ["test/language/statements/throw/S12.13_A2_T2.js",{"sha256":"4ec97ef15323a5d51ebc7357a78c89cfce8e2542044b5fdfdcba3248fe4e71be","kind":"null","probes":1}],
  ["test/language/statements/throw/S12.13_A2_T3.js",{"sha256":"430fc4836bee39d575e4c046768b3363e1398dd69ad354dad167d20e64484a65","kind":"bool","probes":4}],
  ["test/language/statements/throw/S12.13_A2_T4.js",{"sha256":"e727594904ea8d89367c53dbfd35d831c155525ef6f1a03d34a377b11d36febd","kind":"text","probes":2}],
  ["test/language/statements/throw/S12.13_A2_T5.js",{"sha256":"825d47bddc256394ad6e418ca1b2fcc25f523b26e6fd3e06e91b667d1320881a","kind":"number","probes":8}],
  ["test/language/statements/throw/S12.13_A3_T1.js",{"sha256":"8e3efe339e3aa0d5ef92a834e705d7f6571ea5e85a9f42c929dd3adc2886da10","kind":"logic","probes":4}],
  ["test/language/statements/throw/S12.13_A3_T2.js",{"sha256":"e99045489eb2f95613f2d32ea22b59aeae40991c540377934b449514bcc29fce","kind":"concat","probes":2}],
  ["test/language/statements/throw/S12.13_A3_T3.js",{"sha256":"f5624b84da9bd9fe7182db7c745b2d2d0a2f71334ccdc1730c5b611a52544b40","kind":"ops","probes":10}],
  ["test/language/statements/throw/S12.13_A3_T5.js",{"sha256":"630e6053b151b42bb036be54e3d833b4094484811d956469fbc995bbab4a43f4","kind":"ternary","probes":1}],
  ["test/language/statements/try/S12.14_A18_T1.js",{"sha256":"45402b634c131f7618f77771958f4f412edb3a39d0d502e24f03489d3133def8","kind":"undefined","probes":1}],
  ["test/language/statements/try/S12.14_A18_T2.js",{"sha256":"08f9ac1185ca26fb38209feb82c1e4f1195094fe9ef7ab9092602be82ad9823c","kind":"null","probes":1}],
  ["test/language/statements/try/S12.14_A18_T3.js",{"sha256":"d53f9342008604a15b34e0efb0d07efa0dfb34a492c17b4f3510691c3b4bb255","kind":"boolLogic","probes":6}],
  ["test/language/statements/try/S12.14_A18_T4.js",{"sha256":"25f5399e7073cd66cf0dd1263742964f9f51c3f8f09400ee152abfb2faaa1110","kind":"textConcat","probes":4}],
  ["test/language/statements/try/S12.14_A18_T5.js",{"sha256":"fcda46fe31fe0e5a797631e16f61e5d8136c77948752d4296abc1e9271e242b3","kind":"numberOps","probes":11}],
]);

const names = ["a","b","ex","inCatch","e","err"];

function plan(kind) {
  const final = new Map(), events = [], same = [];
  function put(key,v) {
    events.push(["set",key,v]);
    final.set(key,v);
  }
  function get(...keys) {
    for (const key of keys) events.push(["get",key,final.get(key)]);
  }
  function testB(v) { put("b",v); get("b"); }
  switch (kind) {
    case "flag":
      put("inCatch",false);
      same.push(["expected_message","expected_message"]);
      put("inCatch",true);
      get("inCatch");
      same.push([true,true]);
      break;
    case "undefined":
    case "null":
      break;
    case "bool":
    case "boolLogic":
      testB(false);
      testB(true);
      if (kind === "boolLogic") { testB(true); testB(true); }
      break;
    case "text":
    case "textConcat":
      testB("exception #1");
      if (kind === "textConcat") {
        put("a","exception"); put("b"," #1"); get("a","b");
      }
      break;
    case "number":
    case "numberOps":
      testB(13);
      if (kind === "numberOps") {
        put("a",3); put("b",10); get("a","b");
        put("ex",2/3); get("ex");
      }
      same.push([NaN,NaN,"e is NaN"],[-0,-0]);
      break;
    case "logic":
      testB(true); testB(true); testB(true);
      break;
    case "concat":
      put("b","exception"); put("a"," #1"); get("b","a");
      break;
    case "ops":
      put("b",10); put("a",3); get("a","b");
      break;
    case "ternary":
      put("a",true); put("b",false); get("a","b");
      break;
    default: assert.fail(kind);
  }
  return { final,events,same };
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  const { final,events,same } = plan(spec.kind);
  for (const name of names) assert.equal(name in ctx,false,path);
  const checked = sameChecks(ctx,path,same);
  const passed = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    checked();
    passed();
    bindings(ctx,path,names,final);
    if (events.length) {
      instrument(row,mode,spec,source,extra => {
        const complete = counters(extra,path,final.keys(),events);
        return value => {
          assert.equal(value,undefined,path);
          complete();
        };
      });
    }
  };
});
