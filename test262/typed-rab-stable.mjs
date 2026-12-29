import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { observeWindow } from "./resize-window.mjs";
import { observeAt } from "./resize-at.mjs";
import { observeStable } from "./resize-stable.mjs";

const pattern = /^test\/built-ins\/TypedArray\/prototype\/([a-zA-Z]+)\/resizable-buffer\.js$/;

export function typedRABStableProfile(path) {
  const method = pattern.exec(path)?.[1];
  if (["slice","subarray"].includes(method)) return "typedRABWindow";
  if (method === "at" || path === "test/built-ins/TypedArray/prototype/at/coerced-index-resize.js")
    return "typedRABAt";
  if (["map","filter"].includes(method)) return "typedRABResult";
  if (["entries","keys","values"].includes(method)) return "typedRABViews";
  if (["includes","indexOf","lastIndexOf","join"].includes(method)) return "typedRABLocate";
  if (["some","every","find","findLast","findIndex","findLastIndex"].includes(method))
    return "typedRABStable";
  if (["forEach","reduce","reduceRight"].includes(method)) return "typedRABStableArray";
}

export function typedRABStableMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABStableProfile(path),path);
  const includes = ["resizableArrayBufferUtils.js"];
  if (["typedRABStableArray","typedRABViews","typedRABResult","typedRABWindow"].includes(profile)) includes.unshift("compareArray.js");
  const features = ["resizable-arraybuffer"];
  if (path.includes("/includes/")) features.push("Array.prototype.includes");
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,includes,
     ["assert.js","sta.js",...includes]],path);
}

export function typedRABStablePlan(row,source,harness,profile) {
  const {path} = row;
  typedRABStableMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  verifyResizeHelpers(row,harness,["typedRABStableArray","typedRABViews","typedRABResult","typedRABWindow"].includes(profile));
  const observe = profile === "typedRABWindow" ? observeWindow :
    profile === "typedRABAt" ? observeAt : observeStable;
  return ctx => observe(ctx,path,constructors(ctx,path),{typed:true});
}
