import assert from "node:assert/strict";

const html = /^String\/prototype\/(?:anchor|big|blink|bold|fixed|fontcolor|fontsize|italics|link|small|strike|sub|sup)\/(?:B\.2\.3\.(?:[2-9]|1[0-4])|this-val-tostring-err|attr-tostring-err)\.js$/;
const prefix = "test/annexB/built-ins/";
const string = /^String\/prototype\/(?:anchor|big|blink|bold|fixed|fontcolor|fontsize|italics|link|small|strike|sub|sup)\/(?:length|name|prop-desc|not-a-constructor)\.js$/;
const trim = /^String\/prototype\/trim(?:Left|Right)\/(?:length|name|prop-desc)\.js$/;
const date = /^Date\/prototype\/(?:(?:getYear|setYear)\/(?:length|name|not-a-constructor)|getYear\/B\.2\.4|setYear\/B\.2\.5|toGMTString\/(?:prop-desc|not-a-constructor))\.js$/;
const global = /^(?:un)?escape\/(?:length|name)\.js$/;

// A file name selects the optional library and harness. The observed object,
// key, descriptor fields and arguments must all come from the checked source.
export function annexMethod(path) {
  if (!path.startsWith(prefix)) return;
  const site = path.slice(prefix.length);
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
  assert.deepEqual(row.flags,[],row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  const features = profile === "annexConstructors" ? ["Reflect.construct","arrow-function"] : [];
  if (trim.test(row.path.slice(prefix.length)) || (profile === "annexAlias" && row.path.startsWith(prefix+"String/"))) {
    features.push("string-trimming");
    if (row.path.endsWith("/name.js"))
      features.push(row.path.includes("/trimLeft/") ? "String.prototype.trimStart" : "String.prototype.trimEnd");
  }
  assert.deepEqual(row.features,features,row.path);
  if (profile === "annexHtml" || profile === "annexAlias" || profile === "annexDateBrand") {
    assert.deepEqual(row.includes,[],row.path);
    return;
  }
  assert.deepEqual(row.includes,[profile === "annexConstructors" ? "isConstructor.js" : "propertyHelper.js"],row.path);
}
