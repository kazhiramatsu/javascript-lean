import assert from "node:assert/strict";

const prefix = /^test\/built-ins\/(Map|Set)IteratorPrototype\/(.+)\.js$/;
const next = /^next\/(?:iteration(?:-mutable)?|does-not-have-mapiterator-internal-slots(?:-map|-set)?|this-not-object-throw-(?:keys|values|entries|prototype-iterator))$/;

export function resumeSite(path) {
  const site = prefix.exec(path)?.[2];
  if (site === "Symbol.toStringTag" || site === "next/name" || site === "next/length")
    return "keyedResumeMetadata";
  if (site && next.test(site)) return "keyedResume";
}

export function resumeMetadata(row,profile) {
  assert.equal(resumeSite(row.path),profile,row.path);
  const [,kind,site] = prefix.exec(row.path);
  const meta = profile === "keyedResumeMetadata";
  const includes = meta ? ["propertyHelper.js"] : [];
  const features = site === "Symbol.toStringTag"
    ? kind === "Map" ? ["Symbol.iterator","Symbol.toStringTag"] : ["Symbol.toStringTag","Symbol.iterator"]
    : meta ? [] : site.startsWith("next/this-not-object-")
      ? ["Symbol","Symbol.iterator"] : ["Symbol.iterator"];
  assert.deepEqual(row.features,features,row.path);
  assert.deepEqual(row.includes,includes,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,[],row.path);
}
