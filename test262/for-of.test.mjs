import test from "node:test";
import assert from "node:assert/strict";
import { forOfMetadata, forOfPlan, loopProfileFor } from "./for-of.mjs";
import { observer, verifyResizeHarness } from "./for-of-resize.mjs";
import { observer as tryCompletion, permitsEval as permitsTryCompletionEval } from "./try-completion.mjs";
import { tryScope, tryScopeEval, permitsEval as permitsTryScopeEval } from "./try-scope.mjs";
import { observer as evalObserver, permitsEval } from "./for-in-eval.mjs";
import { observer as jumpEval, permitsEval as permitsJump } from "./jump-eval.mjs";
import { switchScope, switchScopeEval, permitsEval as permitsSwitchEval } from "./switch-scope.mjs";
import { evalObserver as ifChoiceEval, permitsEval as permitsIfEval } from "./if-choice.mjs";

test("switch, if and jump eval permissions require the exact script and modes", () => {
  for (const [observer,profile,permit,flags,modes] of [
    [jumpEval,"jumpEval",permitsJump,[],["sloppy","strict"]],
    [switchScopeEval,"switchScopeEval",permitsSwitchEval,["noStrict"],["sloppy"]],
    [ifChoiceEval,"ifChoiceEval",permitsIfEval,[],["sloppy","strict"]]
  ]) {
    assert.ok(observer.paths.length);
    for (const path of observer.paths) {
      const { sha256 } = observer.get(path);
      const row = { path,sha256,phase:"positive",type:null,flags,includes:[],modes,harness:["assert.js","sta.js"] };
      assert.equal(loopProfileFor(path),profile);
      assert.ok(permit(row));
      assert.equal(forOfMetadata(row,profile).sha256,sha256);
      for (const edit of [{ path:path+"x" },{ sha256:"" },{ modes:["strict"] }]) {
        assert.equal(permit({ ...row,...edit }),false);
        assert.throws(() => forOfMetadata({ ...row,...edit },profile));
      }
      assert.throws(() => forOfPlan(row,"changed source",profile,new Map()));
    }
  }
});

test("only the generated redeclaration script accepts the generated flag", () => {
  for (const path of switchScope.paths) {
    const { sha256 } = switchScope.get(path);
    const flags = path.includes("/syntax/redeclaration/") ? ["generated"] : [];
    const row = { path,sha256,phase:"positive",type:null,flags,includes:[],modes:["sloppy","strict"],
      harness:["assert.js","sta.js"] };
    assert.equal(forOfMetadata(row,"switchScope").sha256,sha256);
    assert.equal(permitsSwitchEval(row),false);
    assert.throws(() => forOfMetadata({ ...row,flags:flags.length ? [] : ["generated"] },"switchScope"));
  }
});

test("direct eval of try completions requires the unchanged script and both modes", () => {
  assert.equal(tryCompletion.paths.length,1);
  const [path] = tryCompletion.paths;
  const profile = loopProfileFor(path);
  assert.equal(profile,"tryCompletion");
  const row = {path,sha256:tryCompletion.get(path).sha256,phase:"positive",type:null,
    flags:[],modes:["sloppy","strict"],harness:["assert.js","sta.js"],includes:[]};
  assert.ok(permitsTryCompletionEval(row));
  assert.equal(forOfMetadata(row,profile).sha256,row.sha256);
  for (const edit of [{sha256:""},{path:path+" "},{modes:["strict"]},{modes:["strict","sloppy"]}]) {
    assert.equal(permitsTryCompletionEval({...row,...edit}),false);
    assert.throws(() => forOfMetadata({...row,...edit},profile));
  }
  assert.throws(() => forOfPlan(row,"changed source",profile,new Map()));
});

test("only the exact sloppy catch parameter can evaluate a generated declaration", () => {
  assert.equal(tryScopeEval.paths.length,1);
  assert.equal(tryScope.paths.length,5);
  const [path] = tryScopeEval.paths;
  const profile = loopProfileFor(path);
  assert.equal(profile,"tryScopeEval");
  const { sha256 } = tryScopeEval.get(path);
  const row = {path,sha256,phase:"positive",type:null,flags:["noStrict"],includes:[],
    modes:["sloppy"],harness:["assert.js","sta.js"]};
  assert.ok(permitsTryScopeEval(row));
  assert.equal(forOfMetadata(row,profile).sha256,sha256);
  for (const edit of [{path:tryScope.paths[0]},{sha256:""},{modes:["strict"]},{modes:["sloppy","strict"]}]) {
    assert.equal(permitsTryScopeEval({...row,...edit}),false);
    assert.throws(() => forOfMetadata({...row,...edit},profile));
  }
  for (const edit of [{flags:[]},{harness:[]},{includes:["propertyHelper.js"]}])
    assert.throws(() => forOfMetadata({...row,...edit},profile));
  assert.throws(() => forOfPlan(row,"changed source",profile,new Map()));
});

test("direct eval in for-in requires the pinned source, both modes and the original harness", () => {
  assert.equal(evalObserver.paths.length,4);
  for (const path of evalObserver.paths) {
    const profile = loopProfileFor(path);
    assert.equal(profile,"forInEval");
    const { sha256 } = evalObserver.get(path);
    const row = { path,sha256,phase:"positive",type:null,flags:[],includes:[],
      modes:["sloppy","strict"],harness:["assert.js","sta.js"] };
    assert.ok(permitsEval(row));
    assert.equal(forOfMetadata(row,profile).sha256,sha256);
    const other = evalObserver.paths.find(name => name !== path);
    for (const edit of [{ path:other },{ path:path+"x" },{ sha256:"" }])
      assert.equal(permitsEval({ ...row,...edit }),false);
    for (const edit of [{ path:other },{ sha256:"" },{ flags:["noStrict"] },
        { modes:["strict"] },{ harness:["assert.js"] },{ includes:["propertyHelper.js"] }])
      assert.throws(() => forOfMetadata({ ...row,...edit },profile));
    assert.throws(() => forOfPlan(row,"changed source",profile,new Map()));
  }
});

test("resize grants require the exact source, mode, helpers and their ordered contents", () => {
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  const harness = ["assert.js","sta.js",...includes];
  assert.equal(observer.paths.length,5);
  for (const path of observer.paths) {
    const profile = loopProfileFor(path);
    assert.equal(profile,"forOfResize");
    const { sha256 } = observer.get(path);
    const row = { path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
      includes,harness,sha256 };
    assert.equal(forOfMetadata(row,profile).sha256,sha256);
    for (const edit of [{ sha256:"" }, { includes:[] }, { harness:harness.toReversed() },
        { flags:["onlyStrict"] }, { modes:["strict"] },{ path:path+"x" }])
      assert.throws(() => forOfMetadata({ ...row,...edit },profile));
    assert.throws(() => forOfMetadata(row,"forOfTyped"));
    const wrong = new Map(harness.map(name => [name,""]));
    assert.throws(() => verifyResizeHarness(row,wrong));
    assert.throws(() => verifyResizeHarness({ ...row,harness:[] },wrong));
    assert.throws(() => forOfPlan(row,"changed source",profile,wrong));
  }
});
