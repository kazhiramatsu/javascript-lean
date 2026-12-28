import assert from "node:assert/strict";
import { fromAsyncRoot } from "./iterator-async-metadata.mjs";
import { copyProfile, copyMetadata, monitorCopy } from "./iterator-copy.mjs";
import { rejectProfile, rejectMetadata, monitorReject } from "./iterator-reject.mjs";
import { thenableProfile, thenableMetadata, monitorThenable } from "./iterator-thenable.mjs";
import { receiverProfile, receiverMetadata, monitorReceiver } from "./iterator-receiver.mjs";
import { constructionProfile, constructionMetadata, monitorConstruction } from "./iterator-construction.mjs";
import { observationProfile, observationMetadata, monitorObserve } from "./iterator-observe.mjs";
import { namedProfile, namedMetadata, monitorNames } from "./iterator-names.mjs";
import { isolationProfile, isolationMetadata, monitorIsolation } from "./iterator-isolation.mjs";
import { twinProfile, twinMetadata, monitorTwin } from "./iterator-twin.mjs";
import { proxyProfile, proxyMetadata, monitorProxy } from "./iterator-proxy.mjs";
import { mappingProfile, mappingMetadata, monitorMapping } from "./iterator-mapping.mjs";

// The same dispatch applies at discovery, proof routing and both host runs.
// Never let a known source fall through to an unrelated async Script rule.
const groups = [
  [["Proxy"],proxyProfile,proxyMetadata,monitorProxy],
  [["Twin"],twinProfile,twinMetadata,monitorTwin],
  [["Isolation"],isolationProfile,isolationMetadata,monitorIsolation],
  [["Names"],namedProfile,namedMetadata,monitorNames],
  [["Observe"],observationProfile,observationMetadata,monitorObserve],
  [["This","ThisSloppy","ThisStrict"],receiverProfile,receiverMetadata,monitorReceiver],
  [["Construct","ConstructValues"],constructionProfile,constructionMetadata,monitorConstruction],
  [["Copy","CopyValues"],copyProfile,copyMetadata,monitorCopy],
  [["Reject","Close","Wait"],rejectProfile,rejectMetadata,monitorReject],
  [["Thenable","ThenableValues","Finally"],thenableProfile,thenableMetadata,monitorThenable],
  [["Map","MapCounter","MapValues"],mappingProfile,mappingMetadata,monitorMapping],
];
const profiles = new Map();
for (const [keys,,metadata,monitor] of groups) for (const key of keys) {
  const name = "asyncIterator"+key;
  assert.ok(!profiles.has(name),name);
  profiles.set(name,{metadata,monitor});
}

export const fromAsyncKind = kind => profiles.has(kind);

export function fromAsyncProfile(path) {
  if (!path.startsWith(fromAsyncRoot)) return;
  const names = groups.map(([,lookup]) => lookup(path)).filter(Boolean);
  if (!names.length) return;
  assert.equal(names.length,1,path);
  assert.ok(profiles.has(names[0]),path);
  return names[0];
}

export function fromAsyncMetadata(row,profile,source) {
  const expected = fromAsyncProfile(row.path);
  if (!expected && !profiles.has(profile)) return false;
  assert.ok(expected && expected === profile,row.path);
  profiles.get(expected).metadata(row,profile,source);
  return true;
}

export function monitorFromAsync(ctx,path) {
  const name = fromAsyncProfile(path);
  assert.ok(name,path);
  return profiles.get(name).monitor(ctx,path);
}
