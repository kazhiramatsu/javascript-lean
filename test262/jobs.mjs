// Isolate the event loop from the controller. The tests in the async
// profile use only intrinsic promises. Every microtask belongs to its
// Script realm. Host timers and other sources of asynchronous work are
// outside this profile.
import { relationBrandMetadata, monitorRelationBrand } from "./async-relation-brand.mjs";
import { literalSuperMetadata, monitorLiteralSuper } from "./async-literal-super.mjs";
import { asyncAwaitReactionMetadata, monitorAsyncAwaitReaction } from "./async-await-reaction.mjs";
import { asyncAwaitOrderMetadata, monitorAsyncAwaitOrder } from "./async-await-order.mjs";
import { asyncClassSuperMetadata, monitorAsyncClassSuper } from "./async-class-super.mjs";
import { asyncTargetUnaryMetadata, monitorAsyncTargetUnary } from "./async-target-unary.mjs";
import { privateCallMetadata, monitorPrivateCall } from "./async-private-call.mjs";
import assert from "node:assert/strict";
import { ermClosedMetadata, monitorErmClosed } from "./erm-closed.mjs";
import { ermOrderMetadata, monitorErmOrder } from "./erm-order.mjs";
import { ermStateMetadata, monitorErmState } from "./erm-state.mjs";
import { ermFailureMetadata, monitorErmFailure } from "./erm-failure.mjs";
import { ermAbruptMetadata, monitorErmAbrupt } from "./erm-abrupt.mjs";
import { ermSuppressedMetadata, monitorErmSuppressed } from "./erm-suppressed.mjs";
import { ermFlowMetadata, monitorErmFlow } from "./erm-flow.mjs";
import { ermLoopMetadata, monitorErmLoop } from "./erm-loop.mjs";
import { ermYieldMetadata, monitorErmYield } from "./erm-yield.mjs";
import { harnessDoneMetadata, monitorHarnessDone } from "./harness-done.mjs";
import { harnessThrowMetadata, monitorHarnessThrow, throwRealm } from "./harness-throw.mjs";
import { harnessWaitMetadata, monitorHarnessWait } from "./harness-wait.mjs";
import { ermDiscardMetadata, monitorErmDiscard } from "./erm-discard.mjs";
import { asyncSumMetadata, monitorAsyncSum } from "./async-sum.mjs";
import { asyncAtomicDeadlineMetadata, monitorAsyncAtomicDeadline } from "./async-atomic-deadline.mjs";
import { asyncAtomicNotifyMetadata, monitorAsyncAtomicNotify, drainAtomicWait } from "./async-atomic-notify.mjs";
import { asyncAtomicImmediateMetadata, monitorAsyncAtomicImmediate } from "./async-atomic-immediate.mjs";
import { resourceEffectMetadata, monitorResourceEffects } from "./resource-effects.mjs";
import { chainAwaitMetadata, monitorChainAwait } from "./chain-await.mjs";
import { optionalAwaitMetadata, monitorOptionalAwait } from "./optional-await.mjs";
import { interleavedMetadata, monitorInterleaved } from "./interleaved.mjs";
import { forOfUsingDraftMetadata, monitorForOfUsing } from "./for-of-using-draft.mjs";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { createContext, Script } from "node:vm";
import { setImmediate } from "node:timers/promises";
import { activationProfile, activationMetadata, monitorActivation } from "./activation.mjs";
import { evalDefaultProfile, evalDefaultMetadata, evalDefaultStrings,
  monitorEvalDefault } from "./eval-default.mjs";
import { yieldMethodMetadata, monitorYieldMethod } from "./yield-method.mjs";
import { monitorYieldTicks } from "./yield-ticks.mjs";
import { yieldIdentifierProfile, yieldIdentifierMetadata, monitorYieldIdentifier } from "./yield-identifier.mjs";
import { yieldFlowProfile, yieldFlowMetadata, monitorYieldFlow } from "./async-yield-flow.mjs";
import { withMaskProfile, withMaskMetadata, monitorWithMask } from "./with-mask.mjs";
import { namedScopeProfile, namedScopeMetadata, monitorNamedScope } from "./named-scope.mjs";
import { constructMetadata, monitorConstruct } from "./async-construct.mjs";
import { reentryMetadata, monitorReentry } from "./reentry.mjs";
import { usingEvalStrings } from "./using-eval.mjs";
import { usingMetadata, monitorUsing } from "./using.mjs";
import { generatorResourceMetadata, monitorGeneratorResource } from "./generator-resource.mjs";
import { asyncDisposeMetadata, monitorAsyncDispose } from "./async-dispose.mjs";
import { fromHelpersMetadata, monitorFromHelpers } from "./from-helpers.mjs";
import { noDiagnostic } from "./inventory.mjs";
import { fromAsyncMetadata, monitorFromAsync } from "./iterator-from-async.mjs";
import { fromSyncMetadata, monitorFromSync } from "./from-sync.mjs";
import { forbiddenMetadata, monitorForbidden } from "./async-forbidden.mjs";
import { evalMetadata } from "./eval-arguments.mjs";

const entry = fileURLToPath(import.meta.url);
const helpers = ["assert.js", "sta.js", "doneprintHandle.js"];
const extras = ["compareArray.js", "propertyHelper.js", "promiseHelper.js", "asyncHelpers.js"];

export function asyncAndCompare(includes) {
  return includes.length === 2 && includes[0] === "asyncHelpers.js" && includes[1] === "compareArray.js";
}

export function compareAndSequence(includes) {
  return includes.length === 2 && includes[0] === "compareArray.js" && includes[1] === "promiseHelper.js";
}

export function observeAsync(cases, harness) {
  if (cases.length === 0) return 0;
  let expected = 0;
  const required = new Set(helpers);
  const tests = cases.map(({ row, source, profile }) => {
    assert.ok(!noDiagnostic.includes(row.path),row.path);
    const fromAsync = fromAsyncMetadata(row,profile,source);
    const tryArgs = profile === "asyncPromiseTryArgs";
    if (tryArgs) {
      assert.deepEqual(row.flags, ["async"], row.path);
      assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
      assert.ok(asyncAndCompare(row.includes), row.path);
    }
    const yieldIdentifier = yieldIdentifierProfile(profile) ? yieldIdentifierMetadata(row,profile) : null;
    const yieldFlow = yieldFlowProfile(profile) ? yieldFlowMetadata(row,profile) : null;
    const constructorProbe = profile === "asyncPromiseFinallyConstructor" || profile === "asyncYieldFlowConstructor";
    if (constructorProbe) {
      assert.deepEqual(row.flags, ["async"], row.path);
      assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
      assert.deepEqual(row.includes, ["isConstructor.js"], row.path);
    }
    const resourceEffect = resourceEffectMetadata(row,profile);
    const using = usingMetadata(row,profile) ? profile : null;
    const ermOrder = ermOrderMetadata(row,profile,source);
    const ermFlow = ermFlowMetadata(row,profile,source);
    const ermLoop = ermLoopMetadata(row,profile,source);
    const ermYield = ermYieldMetadata(row,profile,source);
    const harnessDone = harnessDoneMetadata(row,profile,source,harness);
    const harnessThrow = harnessThrowMetadata(row,profile,source,harness);
    const harnessWait = harnessWaitMetadata(row,profile,source,harness);
    const ermDiscard = ermDiscardMetadata(row,profile,source);
    assert.ok(harnessWait || harnessThrow || harnessDone || ermDiscard || ermYield || ermLoop || ermFlow || ermOrder || resourceEffect || using || constructorProbe || tryArgs || fromAsync || row.includes.length === 0 ||
      (row.includes.length === 1 && extras.includes(row.includes[0])) ||
      compareAndSequence(row.includes), row.path);
    assert.deepEqual(row.harness, [...helpers, ...row.includes], row.path);
    for (const name of row.includes) required.add(name);
    assert.equal(row.phase, "positive");
    assert.ok(row.flags.includes("async"));
    assert.ok(row.modes.every(m => m === "sloppy" || m === "strict"));
    expected += row.modes.length;
    const mask = withMaskProfile(profile) ? withMaskMetadata(row,profile) : null;
    const named = namedScopeProfile(profile) ? namedScopeMetadata(row,profile) : null;
    const directEval = profile === "asyncEvalParams";
    const construct = profile === "asyncGeneratorConstruct";
    if (construct) constructMetadata(row,profile);
    const reentry = profile === "asyncGeneratorReentry";
    if (reentry) reentryMetadata(row,true);
    const optionalAwait = profile === "asyncOptionalAwait";
    if (optionalAwait) optionalAwaitMetadata(row,source);
    const chainAwait = profile === "asyncChainAwait" || profile === "asyncChainReturn"
      ? chainAwaitMetadata(row,profile,source) : null;
    const interleaved = profile === "asyncInterleaved";
    if (interleaved) interleavedMetadata(row,source);
    const resourceLoop = profile === "asyncForOfUsingDraft";
    if (resourceLoop) forOfUsingDraftMetadata(row,profile,source);
    const resources = profile === "asyncGeneratorResource" ? profile : null;
    if (resources) generatorResourceMetadata(row,profile);
    const dispose = profile === "asyncDisposeReturn" && asyncDisposeMetadata(row,profile) ? profile : null;
    const fromHelpers = profile === "asyncFromHelpers";
    if (fromHelpers) fromHelpersMetadata(row);
    const fromSync = profile === "asyncFromSync";
    if (fromSync) fromSyncMetadata(row,true);
    const forbidden = profile === "asyncForbidden";
    if (forbidden) forbiddenMetadata(row);
    if (directEval) evalMetadata(row, profile);
    return { path: row.path, modes: row.modes, extras: row.includes, source, fromAsync, resourceEffect,
      atomicDeadline: asyncAtomicDeadlineMetadata(row,profile,source,harness),
      atomicNotify: asyncAtomicNotifyMetadata(row,profile,source,harness),
      atomicImmediate: asyncAtomicImmediateMetadata(row,profile,source,harness),
      relationBrand: relationBrandMetadata(row,profile,source),
      literalSuper: literalSuperMetadata(row,profile,source),
      ermClosed: ermClosedMetadata(row,profile,source),
      ermOrder,
      ermState: ermStateMetadata(row,profile,source),
      ermFailure: ermFailureMetadata(row,profile,source),
      ermAbrupt: ermAbruptMetadata(row,profile,source),
      ermSuppressed: ermSuppressedMetadata(row,profile,source),
      ermFlow,
      ermLoop,
      ermYield,
      harnessDone,
      harnessThrow,
      harnessWait,
      ermDiscard,
      sum: asyncSumMetadata(row,profile,source),
      awaitReaction: asyncAwaitReactionMetadata(row,profile,source),
      awaitOrder: asyncAwaitOrderMetadata(row,profile,source),
      classSuper: asyncClassSuperMetadata(row,profile,source),
      targetUnary: asyncTargetUnaryMetadata(row,profile,source),
      privateCall: privateCallMetadata(row,profile,source),
      doneArity: profile === "asyncIteratorFinally" ? 1 : 0, named, mask,
      activation: activationProfile(profile) ? activationMetadata(row,profile) : null,
      defaults: evalDefaultProfile(profile) ? evalDefaultMetadata(row,profile) : null,
      yieldMethod: profile === "asyncYieldMethod" ? yieldMethodMetadata(row) : null,
      yieldIdentifier, yieldFlow, yieldTicks: profile === "asyncYieldTicks",
      directEval, construct, forbidden, fromSync, resources, using, dispose, fromHelpers, resourceLoop, interleaved, optionalAwait, chainAwait, reentry };
  });
  // Let late unhandled rejections fail this child before reading the
  // count. No process-wide exception handler is added to the driver.
  const scripts = [...required].map(name => {
    const source = harness.get(name);
    assert.equal(typeof source, "string", name);
    return [name, source];
  });
  const input = JSON.stringify({ tests, scripts });
  const count = execFileSync(process.execPath, ["--unhandled-rejections=strict", entry], {
    input, encoding: "utf8", stdio: "pipe", timeout: 90000,
  });
  assert.equal(count, String(expected) + "\n");
  return expected;
}

// Capture the hooks in a closure. A test cannot impersonate $DONE by
// writing the expected line to print or by calling a report global.
const monitor = new Script(`
  (note, fail, compared) => {
    const done = $DONE;
    $DONE = function(value) {
      note(value,arguments.length);
      return Reflect.apply(done,this,arguments);
    };
    const observe = (obj, key) => {
      const check = obj[key];
      if (typeof check !== "function") return;
      obj[key] = new Proxy(check, {
        apply(fn, receiver, args) {
          if (compared) compared(key);
          try { return Reflect.apply(fn, receiver, args); }
          catch (error) { fail(error); throw error; }
        },
      });
    };
    for (const key of ["sameValue", "notSameValue", "throws", "compareArray"]) observe(assert, key);
    for (const key of ["assert", "verifyProperty", "checkSequence", "checkSettledPromises"]) observe(globalThis, key);
  }
`, { filename: "async-observation.js" });

// Modules use the host microtask queue so that evaluation can resume.
// Scripts keep their per-context checkpoint. Both require the harness
// report and the actual callback, once, after the final microtask.
export function completionMonitor(ctx, label, expectedFailure = false, expectedComparisons, allAssertions = false, exactDone = false, doneArity, checkpoint) {
  const capture = captureCompletion(ctx,label,checkpoint,allAssertions,
    expectedComparisons !== undefined,expectedFailure);
  return async () => {
    const check = await capture();
    check(expectedFailure,expectedComparisons,exactDone,doneArity);
  };
}

// For timed diagnostics the worker sends its clock samples independently
// of $DONE. Wait for all jobs first, then compare the callback with the
// branch forced by those samples, including the exact failed assertion.
export function measuredCompletionMonitor(ctx,label,checkpoint) {
  const capture = captureCompletion(ctx,label,checkpoint,true,true,true);
  return async () => {
    const check = await capture();
    return (expectedComparisons,message) => {
      assert.ok(Number.isSafeInteger(expectedComparisons) && expectedComparisons > 0,label);
      assert.ok(message === undefined || typeof message === "string" && message.length > 0,label);
      check(message !== undefined,expectedComparisons,true,1,message);
    };
  };
}

function captureCompletion(ctx,label,checkpoint,allAssertions,track,failures) {
  let comparisons = 0;
  const events = [], printed = [], errors = [], arities = [];
  const ErrorClass = failures ? ctx.Test262Error : null;
  Object.defineProperty(ctx, "print", {
    configurable: true, writable: true, value(value) { printed.push(value); },
  });
  monitor.runInContext(ctx, { timeout: 1000 })((value,n) => {
    events.push(value);
    arities.push(n);
  }, error => errors.push(error),
    !track ? null : key => {
      if (key === "sameValue" || key === "notSameValue" ||
          (allAssertions && (key === "assert" || key === "throws"))) comparisons++;
    });
  return async () => {
    if (checkpoint) await checkpoint(ctx,() => events.length !== 0);
    await setImmediate();
    return check;
  };
  function check(expectedFailure,expectedComparisons,exactDone,doneArity,message) {
    if (expectedComparisons !== undefined) assert.equal(comparisons, expectedComparisons, label);
    if (expectedFailure) {
      // A paired control can catch a computed key and make a second,
      // unconditional call. Timed diagnostics always require one call.
      const caught = expectedFailure === "catch-then-done";
      assert.ok(caught || expectedFailure === true, label);
      assert.equal(events.length, caught ? 2 : 1, label);
      if (caught) {
        assert.equal(events[1], undefined, label);
        assert.equal(errors.length, 1, label);
      }
      const [error] = events;
      if (message !== undefined) {
        assert.deepEqual(arities,[doneArity],label);
        assert.equal(error?.message,message,label);
      }
      assert.ok(error instanceof ErrorClass && error.constructor === ErrorClass, label);
      assert.ok(errors.length > 0 && errors.every(e => e === error), label);
      const expected = ["Test262:AsyncTestFailure:Test262Error: " + String(error)];
      if (caught) expected.push("Test262:AsyncTestComplete");
      assert.deepEqual(printed, expected, label);
      return;
    }
    assert.equal(errors.length, 0, "suppressed assertion in " + label);
    if (doneArity !== undefined) {
      const detail = printed.filter(x => typeof x === "string").join(" ").slice(0,512);
      assert.deepEqual(arities,[doneArity],detail ? label + " " + detail : label);
    }
    if (exactDone) assert.deepEqual(events, [undefined], label);
    else assert.deepEqual(events.map(Boolean), [false], label);
    assert.deepEqual(printed, ["Test262:AsyncTestComplete"], label);
  }
}

async function drain(test, mode, init, inspect = false) {
  // Keep the two reserved Script globals in sync with Realm.scriptNames.
  // Only the private closure can report a successful call.
  const unexpected = () => { throw new Error("unexpected host call in " + test.path); };
  // A blanket ban would replace a parameter-scope SyntaxError with a
  // host EvalError. Enable strings only for reviewed eval and dynamic
  // constructor cases. Direct eval must retain the intrinsic identity.
  const ctx = createContext({ report: unexpected, assertionFailure: unexpected }, {
    microtaskMode: "afterEvaluate",
    codeGeneration: {
      strings: usingEvalStrings(test.path,test.source,test.using) ||
        evalDefaultStrings(test.path,test.source,test.defaults) ||
        test.directEval === true || test.construct === true || test.named?.strings === true,
      wasm: false,
    },
  });
  if (test.directEval) assert.equal("arguments" in ctx, false, test.path);
  for (const script of init) script.runInContext(ctx, { timeout: 1000 });
  const foreignType = test.harnessThrow?.kind === "foreign" ? throwRealm(ctx,test.path) : null;
  const label = test.path + " (" + mode + ")";
  const check = test.fromAsync || test.dispose || test.resources || test.using
    ? completionMonitor(ctx,label,false,undefined,false,true,test.doneArity)
    : test.relationBrand ? completionMonitor(ctx,label,false,test.relationBrand.probes,false,true,1)
    : test.atomicDeadline ? completionMonitor(ctx,label,false,test.atomicDeadline.probes,true,true,0,drainAtomicWait)
    : test.atomicNotify ? completionMonitor(ctx,label,false,test.atomicNotify.probes,false,true,1,drainAtomicWait)
    : test.atomicImmediate ? completionMonitor(ctx,label,false,test.atomicImmediate.probes,false,true,1)
    : test.literalSuper ? completionMonitor(ctx,label,false,test.literalSuper.probes,false,true,1)
    : test.ermClosed ? completionMonitor(ctx,label,false,test.ermClosed.probes,true,true,0)
    : test.ermOrder ? completionMonitor(ctx,label,false,test.ermOrder.probes,true,true,0)
    : test.ermState ? completionMonitor(ctx,label,false,test.ermState.probes,true,true,0)
    : test.ermFailure ? completionMonitor(ctx,label,false,test.ermFailure.probes,true,true,0)
    : test.ermAbrupt ? completionMonitor(ctx,label,false,test.ermAbrupt.probes,true,true,0)
    : test.ermSuppressed ? completionMonitor(ctx,label,false,test.ermSuppressed.probes,true,true,0)
    : test.ermFlow ? completionMonitor(ctx,label,false,test.ermFlow.probes,true,true,0)
    : test.ermLoop ? completionMonitor(ctx,label,false,test.ermLoop.probes,true,true,0)
    : test.ermYield ? completionMonitor(ctx,label,false,test.ermYield.probes,true,true,0)
    : test.harnessDone ? completionMonitor(ctx,label,false,test.harnessDone.probes,true,true,1)
    : test.harnessThrow ? completionMonitor(ctx,label,false,test.harnessThrow.probes,true,true,0)
    : test.harnessWait ? completionMonitor(ctx,label,false,test.harnessWait.probes,true,true,1)
    : test.ermDiscard ? completionMonitor(ctx,label,false,test.ermDiscard.probes,true,true,0)
    : test.sum ? completionMonitor(ctx,label,false,test.sum.probes,true,true,0)
    : test.awaitReaction ? completionMonitor(ctx,label,false,test.awaitReaction.probes,true,true,0)
    : test.awaitOrder ? completionMonitor(ctx,label,false,test.awaitOrder.probes,false,true,1)
    : test.classSuper ? completionMonitor(ctx,label,false,test.classSuper.probes,false,true,1)
    : test.targetUnary ? completionMonitor(ctx,label,false,test.targetUnary.probes,false,true,0)
    : test.privateCall ? completionMonitor(ctx,label,false,test.privateCall.probes,false,true,1)
    : test.chainAwait ? completionMonitor(ctx,label,false,test.chainAwait.probes,false,true,test.chainAwait.helper ? 0 : 1)
    : test.named ? completionMonitor(ctx,label,false,test.named.checks,true,true)
    : test.activation ? completionMonitor(ctx,label,false,test.activation.checks,true,true)
    : test.defaults ? completionMonitor(ctx,label,false,test.defaults.checks,true,true)
    : test.yieldMethod ? completionMonitor(ctx,label,false,test.yieldMethod.checks,true,true)
    : test.yieldTicks ? completionMonitor(ctx,label,false,0,true,true)
    : test.yieldIdentifier ? completionMonitor(ctx,label,false,test.yieldIdentifier.checks,true,true)
    : test.yieldFlow ? completionMonitor(ctx,label,false,test.yieldFlow.count,true,true)
    : test.mask ? completionMonitor(ctx,label,false,test.mask.checks,false,true)
    : completionMonitor(ctx,label);
  const verifyActivation = test.activation ? monitorActivation(ctx,test.path,test.activation) : null;
  const verifyDefault = test.defaults ? monitorEvalDefault(ctx,test.path,test.defaults) : null;
  const verifyMethod = test.yieldMethod ? monitorYieldMethod(ctx,test.path) : null;
  const verifyTicks = test.yieldTicks ? monitorYieldTicks(ctx,test.path) : null;
  const verifyId = test.yieldIdentifier ? monitorYieldIdentifier(ctx,test.path,test.yieldIdentifier) : null;
  const verifyFlow = test.yieldFlow ? monitorYieldFlow(ctx,test.path,test.yieldFlow) : null;
  const verifyMask = test.mask ? monitorWithMask(ctx,test.path,test.mask) : null;
  const verifyScope = test.named ? monitorNamedScope(ctx,test.path,test.named) : null;
  const text = (mode === "strict" ? '"use strict";\n' : "") + test.source;
  const body = new Script(text, { filename: test.path });
  const verifyConstruct = test.construct ? monitorConstruct(ctx,test.path,"asyncGeneratorConstruct") : null;
  const verifyReentry = test.reentry ? monitorReentry(ctx,test.path,true) : null;
  const verifyChainAwait = test.chainAwait ? monitorChainAwait(ctx,test.path,test.chainAwait) : null;
  const verifyOptionalAwait = test.optionalAwait ? monitorOptionalAwait(ctx,test.path) : null;
  const verifyInterleaved = test.interleaved ? monitorInterleaved(ctx,test.path) : null;
  const verifyResourceLoop = test.resourceLoop ? monitorForOfUsing(ctx,test.path) : null;
  const verifyUsing = inspect && test.using ? monitorUsing(ctx,test.path,test.using,mode) : null;
  const verifyResources = inspect && test.resources ? monitorGeneratorResource(ctx,test.path,test.resources) : null;
  const verifyDispose = inspect && test.dispose ? monitorAsyncDispose(ctx,test.path,test.dispose) : null;
  const verifyFromHelpers = test.fromHelpers ? monitorFromHelpers(ctx,test.path) : null;
  const verifyFromSync = test.fromSync ? monitorFromSync(ctx,test.path,true) : null;
  const verifyForbidden = test.forbidden ? monitorForbidden(ctx, test.path) : null;
  const verifyBrand = test.relationBrand ? monitorRelationBrand(ctx,test.path) : null;
  const verifySuper = test.literalSuper ? monitorLiteralSuper(ctx,test.path) : null;
  const verifyErmClosed = inspect && test.ermClosed ? monitorErmClosed(ctx,test.path) : null;
  const verifyErmOrder = inspect && test.ermOrder ? monitorErmOrder(ctx,test.path) : null;
  const verifyErmState = inspect && test.ermState ? monitorErmState(ctx,test.path) : null;
  const verifyErmFailure = inspect && test.ermFailure ? monitorErmFailure(ctx,test.path) : null;
  const verifyErmAbrupt = inspect && test.ermAbrupt ? monitorErmAbrupt(ctx,test.path) : null;
  const verifyErmSuppressed = inspect && test.ermSuppressed ? monitorErmSuppressed(ctx,test.path) : null;
  const verifyErmFlow = inspect && test.ermFlow ? monitorErmFlow(ctx,test.path) : null;
  const verifyErmLoop = inspect && test.ermLoop ? monitorErmLoop(ctx,test.path) : null;
  const verifyErmYield = inspect && test.ermYield ? monitorErmYield(ctx,test.path) : null;
  const verifyHarnessDone = inspect && test.harnessDone ? monitorHarnessDone(ctx,test.path,test.harnessDone) : null;
  const verifyHarnessThrow = inspect && test.harnessThrow ? monitorHarnessThrow(ctx,test.path,test.harnessThrow) : null;
  const verifyHarnessWait = inspect && test.harnessWait ? monitorHarnessWait(ctx,test.path,test.harnessWait) : null;
  const verifyErmDiscard = inspect && test.ermDiscard ? monitorErmDiscard(ctx,test.path) : null;
  const verifySum = inspect && test.sum ? monitorAsyncSum(ctx,test.path) : null;
  const verifyAwaitReaction = inspect && test.awaitReaction ? monitorAsyncAwaitReaction(ctx,test.path) : null;
  const verifyAwaitOrder = inspect && test.awaitOrder ? monitorAsyncAwaitOrder(ctx,test.path) : null;
  const verifyAsyncClassSuper = inspect && test.classSuper ? monitorAsyncClassSuper(ctx,test.path) : null;
  const verifyUnary = inspect && test.targetUnary ? monitorAsyncTargetUnary(ctx,test.path) : null;
  const verifyPrivateCall = test.privateCall ? monitorPrivateCall(ctx,test.path,test.privateCall) : null;
  const verifyDeadline = inspect && test.atomicDeadline ?
    monitorAsyncAtomicDeadline(ctx,test.path,test.atomicDeadline) : null;
  const verifyNotify = inspect && test.atomicNotify ?
    monitorAsyncAtomicNotify(ctx,test.path,test.atomicNotify) : null;
  const verifyImmediate = inspect && test.atomicImmediate ?
    monitorAsyncAtomicImmediate(ctx,test.path,test.atomicImmediate) : null;
  const verifyIterator = inspect && test.fromAsync ? monitorFromAsync(ctx,test.path) : null;
  const verifyEffects = inspect && test.resourceEffect ? monitorResourceEffects(ctx,test.path) : null;
  const result = body.runInContext(ctx, { timeout: 1000 });
  await check();
  verifyBrand?.(result);
  verifySuper?.(result);
  verifyErmClosed?.(result);
  verifyErmOrder?.(result);
  verifyErmState?.(result);
  verifyErmFailure?.(result);
  verifyErmAbrupt?.(result);
  verifyErmSuppressed?.(result);
  verifyErmFlow?.(result);
  verifyErmLoop?.(result);
  verifyErmYield?.(result);
  verifyHarnessDone?.(result);
  const ctor = foreignType?.();
  verifyHarnessThrow?.(result,ctor);
  verifyHarnessWait?.(result);
  verifyErmDiscard?.(result);
  verifySum?.(result);
  verifyAwaitReaction?.(result);
  verifyAwaitOrder?.(result);
  verifyAsyncClassSuper?.(result);
  verifyUnary?.(result);
  verifyPrivateCall?.(result);
  verifyDeadline?.(result);
  verifyNotify?.(result);
  verifyImmediate?.(result);
  verifyIterator?.(result);
  verifyEffects?.();
  verifyActivation?.(result);
  verifyDefault?.(result);
  verifyMethod?.(result);
  verifyTicks?.(result);
  verifyId?.(result);
  verifyFlow?.(result);
  verifyMask?.(result);
  verifyScope?.(result);
  verifyConstruct?.(result);
  verifyReentry?.(result);
  verifyResourceLoop?.(result);
  verifyInterleaved?.(result);
  verifyOptionalAwait?.(result);
  verifyChainAwait?.(result);
  verifyUsing?.(result);
  verifyResources?.(result);
  verifyDispose?.(result);
  verifyFromHelpers?.(result);
  verifyFromSync?.(result);
  if (verifyForbidden) verifyForbidden(result);
}

if (process.argv[1] === entry) {
  const { tests, scripts } = JSON.parse(readFileSync(0, "utf8"));
  const compiled = new Map(scripts.map(([name, text]) =>
    [name, new Script(text, { filename: "harness/" + name })]));
  const base = helpers.map(name => compiled.get(name));
  let count = 0;
  for (const test of tests) for (const mode of test.modes) {
    const init = [...base, ...test.extras.map(name => compiled.get(name))];
    let pass = "original";
    try {
      await drain(test, mode, init);
      pass = "inspection";
      if (test.harnessWait || test.harnessThrow || test.harnessDone || test.classSuper || test.awaitOrder || test.awaitReaction || test.ermClosed || test.ermOrder || test.ermState || test.ermFailure || test.ermAbrupt || test.ermSuppressed || test.ermFlow || test.ermLoop || test.ermYield || test.ermDiscard || test.sum || test.targetUnary || test.using || test.resources || test.dispose || test.fromAsync || test.resourceEffect || test.atomicImmediate || test.atomicNotify || test.atomicDeadline) await drain(test, mode, init, true);
    } catch (error) {
      console.error("Failed async Script",test.path,mode,pass);
      throw error;
    }
    count++;
  }
  console.log(count);
}
