import assert from "node:assert/strict";
import { usingScopeSite, usingScopeMetadata, monitorUsingScope } from "./using-scope.mjs";
import { usingCheckpointSite, usingCheckpointMetadata, monitorUsingCheckpoint } from "./using-checkpoint.mjs";
import { usingInvalidSite, usingInvalidMetadata, monitorUsingInvalid } from "./using-invalid.mjs";
import { usingOrderSite, usingOrderMetadata, monitorUsingOrder } from "./using-order.mjs";
import { usingAccessSite, usingAccessMetadata, monitorUsingAccess } from "./using-access.mjs";
import { usingThrowSite, usingThrowMetadata, monitorUsingThrow } from "./using-throw.mjs";
import { usingAbortedSite, usingAbortedMetadata, monitorUsingAborted } from "./using-aborted.mjs";
import { usingLoopSite, usingLoopMetadata, monitorUsingLoop } from "./using-loop.mjs";
import { usingSuspendSite, usingSuspendMetadata, monitorUsingSuspend } from "./using-suspend.mjs";
import { usingNameSite, usingNameMetadata, monitorUsingName } from "./using-name.mjs";
import { usingSyntaxSite, usingSyntaxMetadata, monitorUsingSyntax } from "./using-syntax.mjs";
import { usingConstantSite, usingConstantMetadata, monitorUsingConstant } from "./using-constant.mjs";
import { usingEvalSite, usingEvalMetadata, monitorUsingEval } from "./using-eval.mjs";
import { usingShadowSite, usingShadowMetadata, monitorUsingShadow } from "./using-shadow.mjs";
import { usingThenSite, usingThenMetadata, monitorUsingThen } from "./using-then.mjs";

const handlers = [
  [["usingThen"],usingThenSite,usingThenMetadata,monitorUsingThen],
  [["usingShadow","usingShadowAsync"],usingShadowSite,usingShadowMetadata,monitorUsingShadow],
  [["usingEval","usingEvalAsync"],usingEvalSite,usingEvalMetadata,monitorUsingEval],
  [["usingConstant","usingConstantAsync"],usingConstantSite,usingConstantMetadata,monitorUsingConstant],
  [["usingSyntax","usingSyntaxAsync","usingSyntaxSloppy","usingSyntaxSloppyAsync"],usingSyntaxSite,usingSyntaxMetadata,monitorUsingSyntax],
  [["usingName","usingNameAsync"],usingNameSite,usingNameMetadata,monitorUsingName],
  [["usingSuspend"],usingSuspendSite,usingSuspendMetadata,monitorUsingSuspend],
  [["usingLoop","usingLoopAsync"],usingLoopSite,usingLoopMetadata,monitorUsingLoop],
  [["usingAborted","usingAbortedAsync"],usingAbortedSite,usingAbortedMetadata,monitorUsingAborted],
  [["usingThrow","usingThrowAsync"],usingThrowSite,usingThrowMetadata,monitorUsingThrow],
  [["usingAccess","usingAccessAsync","usingAccessOrder"],usingAccessSite,usingAccessMetadata,monitorUsingAccess],
  [["usingOrder","usingOrderAsync"],usingOrderSite,usingOrderMetadata,monitorUsingOrder],
  [["usingInvalid","usingInvalidAsync"],usingInvalidSite,usingInvalidMetadata,monitorUsingInvalid],
  [["usingScope","usingScopeAsync"],usingScopeSite,usingScopeMetadata,monitorUsingScope],
  [["usingCheckpoint"],usingCheckpointSite,usingCheckpointMetadata,monitorUsingCheckpoint],
];

const profiles = new Map();
for (const [names,site,metadata,observe] of handlers) {
  for (const name of names) {
    assert.ok(!profiles.has(name),name);
    profiles.set(name,{site,metadata,observe});
  }
}

export const usingProfile = name => profiles.has(name);

export function usingSite(path) {
  for (const [,site] of handlers) {
    const profile = site(path);
    if (profile) return profile;
  }
}

export function usingMetadata(row,profile) {
  const spec = profiles.get(profile);
  if (!spec && !usingSite(row.path)) return false;
  assert.ok(spec,row.path);
  assert.equal(spec.site(row.path),profile,row.path);
  spec.metadata(row,profile);
  return true;
}

export function monitorUsing(ctx,path,profile,mode) {
  const spec = profiles.get(profile);
  assert.equal(spec.site(path),profile,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  return spec.observe(ctx,path,profile,mode);
}
