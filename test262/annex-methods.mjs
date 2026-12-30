import assert from "node:assert/strict";

const html = /^String\/prototype\/(?:anchor|big|blink|bold|fixed|fontcolor|fontsize|italics|link|small|strike|sub|sup)\/(?:B\.2\.3\.(?:[2-9]|1[0-4])|this-val-tostring-err|attr-tostring-err)\.js$/;
const prefix = "test/annexB/built-ins/";
const string = /^String\/prototype\/(?:anchor|big|blink|bold|fixed|fontcolor|fontsize|italics|link|small|strike|sub|sup)\/(?:length|name|prop-desc|not-a-constructor)\.js$/;
const trim = /^String\/prototype\/trim(?:Left|Right)\/(?:length|name|prop-desc)\.js$/;
const date = /^Date\/prototype\/(?:(?:getYear|setYear)\/(?:length|name|not-a-constructor)|getYear\/B\.2\.4|setYear\/B\.2\.5|toGMTString\/(?:prop-desc|not-a-constructor))\.js$/;
const global = /^(?:un)?escape\/(?:length|name)\.js$/;

const legacyDate = new Map([
  ["Date/prototype/getYear/nan.js","annexDateObject"],
  ["Date/prototype/setYear/this-time-nan.js","annexDateObject"],
  ["Date/prototype/getYear/return-value.js","annexDateYear"],
  ["Date/prototype/setYear/this-time-valid.js","annexDateYear"],
  ["Date/prototype/setYear/time-clip.js","annexDateYear"],
  ["Date/prototype/setYear/year-nan.js","annexDateYear"],
  ["Date/prototype/setYear/year-number-absolute.js","annexDateYear"],
  ["Date/prototype/setYear/year-number-relative.js","annexDateYear"],
  ["Date/prototype/setYear/date-value-read-before-tonumber-time-part-correct-when-set-to-invalid.js","annexDateHook"],
  ["Date/prototype/setYear/date-value-read-before-tonumber-time-part-correct-when-set-to-valid.js","annexDateHook"],
  ["Date/prototype/setYear/date-value-read-before-tonumber-when-date-is-invalid.js","annexDateHook"],
  ["Date/prototype/setYear/date-value-read-before-tonumber-when-date-is-valid.js","annexDateHook"],
  ["Date/prototype/setYear/year-to-number-err.js","annexDateThrow"],
]);
const legacyProfiles = new Set(legacyDate.values());

const annexCallTargets = new Set([
  "test/annexB/language/expressions/assignmenttargettype/callexpression-as-for-in-lhs.js",
  "test/annexB/language/expressions/assignmenttargettype/callexpression-as-for-of-lhs.js",
  "test/annexB/language/expressions/assignmenttargettype/callexpression-in-compound-assignment.js",
  "test/annexB/language/expressions/assignmenttargettype/callexpression-in-postfix-update.js",
  "test/annexB/language/expressions/assignmenttargettype/callexpression-in-prefix-update.js",
  "test/annexB/language/expressions/assignmenttargettype/callexpression.js",
  "test/annexB/language/expressions/assignmenttargettype/cover-callexpression-and-asyncarrowhead.js",
]);

// A file name selects the optional library and harness. The observed object,
// key, descriptor fields and arguments must all come from the checked source.
export function annexMethod(path) {
  if (annexCallTargets.has(path)) return "annexCallTarget";
  if (!path.startsWith(prefix)) return;
  const site = path.slice(prefix.length);
  if (/^Function\/createdynfn-(?:(?:no-line-terminator-)?html-close|html-open)-comment-(?:body|params)\.js$/.test(site))
    return "annexDynamicComment";
  if (legacyDate.has(site)) return legacyDate.get(site);
  if (site === "String/prototype/trimLeft/reference-trimStart.js" ||
      site === "String/prototype/trimRight/reference-trimEnd.js" ||
      site === "Date/prototype/toGMTString/value.js") return "annexAlias";
  if (site === "Date/prototype/getYear/this-not-date.js" ||
      site === "Date/prototype/setYear/this-not-date.js") return "annexDateBrand";
  if (html.test(site)) return "annexHtml";
  if (string.test(site) || trim.test(site) || date.test(site) || global.test(site))
    return site.endsWith("/not-a-constructor.js") ? "annexConstructors" : "annexMethods";
}

export function validateAnnexMethod(row,profile) {
  assert.equal(annexMethod(row.path),profile,row.path);
  if (profile === "annexCallTarget") {
    assert.deepEqual([row.type,row.flags,row.features,row.includes,row.harness,row.modes],
      [null,["noStrict"],[],[],["assert.js","sta.js"],["sloppy"]],row.path);
    return;
  }
  assert.deepEqual(row.flags,[],row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  const features = profile === "annexConstructors" ? ["Reflect.construct","arrow-function"] : [];
  if (legacyProfiles.has(profile) && /\/year-(?:nan|to-number-err)\.js$/.test(row.path)) features.push("Symbol");
  if (trim.test(row.path.slice(prefix.length)) || (profile === "annexAlias" && row.path.startsWith(prefix+"String/"))) {
    features.push("string-trimming");
    if (row.path.endsWith("/name.js"))
      features.push(row.path.includes("/trimLeft/") ? "String.prototype.trimStart" : "String.prototype.trimEnd");
  }
  assert.deepEqual(row.features,features,row.path);
  if (legacyProfiles.has(profile) || profile === "annexDynamicComment" || profile === "annexHtml" || profile === "annexAlias" || profile === "annexDateBrand") {
    assert.deepEqual(row.includes,[],row.path);
    return;
  }
  assert.deepEqual(row.includes,[profile === "annexConstructors" ? "isConstructor.js" : "propertyHelper.js"],row.path);
}
