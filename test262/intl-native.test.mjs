import assert from "node:assert/strict";
import test from "node:test";
import { ordinaryScript, observe, route, suggestionInputs } from "./check.mjs";
import { preflightIntlSign } from "./intl-sign.mjs";
import { coverage } from "./coverage.mjs";
import { noDiagnostic } from "./inventory.mjs";
import { intlEmptyPluralPath, intlResultOrderPath, intlVariantsPath, kernelLocale, intlLocalePath, intlPluralPath, intlPluralOrderPath, intlOptionRoute } from "./intl-native.mjs";
import targets from "./targets.json" with { type:"json" };

test("accounting is still required when positive or negative signs are visible", () => {
  const path = "test/intl402/NumberFormat/prototype/format/signDisplay-currency-en-US.js";
  function probe(info) {
    class NumberFormat extends Intl.NumberFormat {
      resolvedOptions() {
        const values = super.resolvedOptions();
        return {...values,currencySign:info(values.signDisplay)};
      }
    }
    preflightIntlSign({Intl:{NumberFormat},Object,Array},path);
  }
  probe(()=>"accounting");
  probe(mode=>mode==="never"?"standard":"accounting");
  assert.throws(()=>probe(()=>"standard"));
  assert.throws(()=>probe(mode=>mode==="never"?"unknown":"accounting"));
});

test("sign display binds the locale data, exact feature and both modes", () => {
  const path = "test/intl402/NumberFormat/prototype/format/signDisplay-currency-de-DE.js";
  const sha256 = "a1a261933dce831e9a8d872718858647e85e61d59141535af0cb34c65b55525a";
  const profile = "intlSign";
  const row = {path,sha256,phase:"positive",type:null,flags:[],features:["Intl.NumberFormat-unified"],
    includes:[],harness:["assert.js","sta.js"],modes:["sloppy","strict"]};
  route(row,profile);
  const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
  const proof = {path,profile,sha256,modes:row.modes};
  assert.deepEqual(coverage(inventory,[proof]).summary.signPatterns,{files:1,variants:2});
  for (const change of [{sha256:""},{features:["Intl.NumberFormat-v3"]},{modes:["strict"]}])
    assert.throws(()=>route({...row,...change},profile));
  assert.throws(()=>coverage(inventory,[{...proof,profile:"intlNumeral"}]));
  assert.throws(()=>coverage(inventory,[{...proof,profile:"intlSignParts"}]));
});

test("only RFC-dependent transformed extensions contribute to the grammar counter", () => {
  const rows = [
    ["invalid","intlTransform","e29c14da46efd8fd4b2ee7f465212aafaef05fa17a2f883cc50e1a8dd94385e6"],
    ["valid","intlTransformRFC","415b510ac2f90e73b0ca0d0c40a5de1c2fda9c10359b67204aac0ae162e2d9f6"],
    ["canonical","intlTransformRFC","3d2bfcd7317fa52fdaec3a25d7cbd4bc94440a2adfa97c43cc60576828875242"]
  ].map(([kind,profile,sha256]) => {
    const path = "test/intl402/Intl/getCanonicalLocales/transformed-ext-"+kind+".js";
    const row = {path,sha256,phase:"positive",type:null,flags:[],features:[],includes:["testIntl.js"],
      harness:["assert.js","sta.js","testIntl.js"],modes:["sloppy","strict"]};
    route(row,profile);
    return [path,row,{path,profile,sha256,modes:row.modes}];
  });
  const inventory = {files:new Map(rows),read:()=>"/*---*/0;"};
  const proofs = rows.map(([, ,p]) => p);
  assert.deepEqual(coverage(inventory,proofs).summary.transformGrammar,{files:2,variants:4});
  assert.throws(() => coverage(inventory,[{...proofs[1],profile:"intlTransform"}]));
  assert.throws(() => coverage(inventory,[{...proofs[0],profile:"intlTransformRFC"}]));
});

test("the sixth yes-to-true locale result stays a separate receipt", () => {
  const profile = "intlTagAliasYes";
  const path = "test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-yes-to-true.js";
  const sha256 = "1eb41a2cd01b1a3779c65d946ab2f6efe352abafa4331e585e8c80a07bfbc696";
  const row = {path,sha256,flags:[],features:[],includes:["testIntl.js"],
    harness:["assert.js","sta.js","testIntl.js"],phase:"positive",type:null,modes:["sloppy","strict"]};
  route(row,profile);
  const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
  const proof = {path,profile,sha256,modes:row.modes};
  const {summary} = coverage(inventory,[],[proof]);
  assert.equal(summary.divergences.variants,2);
  assert.equal(summary.aliasData.files,0);
  assert.throws(()=>coverage(inventory,[proof]));
  assert.throws(()=>coverage(inventory,[],[{...proof,profile:"intlTagAlias"}]));
  assert.throws(()=>route({...row,sha256:"0".repeat(64)},profile));
  assert.throws(()=>route({...row,includes:[]},profile));
});

test("explicit true and the CLDR yes aliases use disjoint receipt sets", () => {
  const profile = "intlUnicodeKeysDifference";
  const path = "test/intl402/Locale/constructor-unicode-extension-uvalue-yes.js";
  const sha256 = "7d92f2c9873132c035cd40350ddb6fecda724cc43bffc8db4cb1a5fb2d172950";
  const row = {path,sha256,features:["Intl.Locale"],flags:[],includes:[],harness:["assert.js","sta.js"],
    phase:"positive",type:null,modes:["sloppy","strict"]};
  route(row,profile);
  const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
  const proof = {path,profile,sha256,modes:row.modes};
  assert.equal(coverage(inventory,[],[proof]).summary.divergences.variants,2);
  assert.throws(()=>coverage(inventory,[proof]));
  assert.throws(()=>coverage(inventory,[],[{...proof,profile:"intlUnicodeKeys"}]));
  assert.throws(()=>route(row,"intlUnicodeKeys"));
  assert.throws(()=>route({...row,path:path.replace("-yes","-true")},profile));
});

test("Intl.Locale option case and empty keyword failures require separate receipts", () => {
  const profile = "intlKeywordDifference";
  assert.equal(targets.intlKeyword.length,8);
  assert.deepEqual(targets[profile],[]);
  for (const [leaf,features,sha256] of [
    ["calendar/canonicalize-case.js",["Intl.Locale"],
      "e5685059d997ed885940cfa796c4a12bf5550b4ae0b07ed83690ddbd3f5aa530"],
    ["getCollations/preferred-from-unicode-extension-true-empty.js",["Intl.Locale","Intl.Locale-info"],
      "dd26bbd2cbb1cce619bf4f112f9dcebbe3e7b175e2b20f11f0cb5de092e67c10"]
  ]) {
    const path = "test/intl402/Locale/prototype/" + leaf;
    const row = {path,sha256,features,flags:[],includes:[],harness:["assert.js","sta.js"],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
    const proof = {path,profile,sha256,modes:row.modes};
    assert.equal(coverage(inventory,[],[proof]).summary.divergences.variants,2);
    assert.throws(()=>coverage(inventory,[proof]));
    assert.throws(()=>coverage(inventory,[],[{...proof,profile:"intlKeyword"}]));
    assert.throws(()=>route(row,"intlKeyword"));
    assert.throws(()=>route({...row,sha256:""},profile));
  }
});

test("catalog differences stay separate and freshness needs no locale premise", () => {
  const files = new Map(), receipts = [];
  for (const [leaf,features,includes,profile,sha256] of [
    ["Intl/supportedValuesOf/currencies-accepted-by-DisplayNames.js",
      ["Intl-enumeration","Intl.DisplayNames","Array.prototype.includes"],[],
      "intlCatalogDisplay","245daa12b1f421b5aafea721375297eb052dea2d84ebe1ce1d3c55d8f106046f"],
    ["Intl/supportedValuesOf/collations-accepted-by-Collator.js",
      ["Intl-enumeration","Array.prototype.includes"],["testIntl.js"],
      "intlCatalogDisplayCollation","3dfd22c9ec8687820954307961efdf242a6ad9c29c2bca8ee8814ed8109c55e1"],
    ["Intl/supportedValuesOf/timeZones-include-non-continental.js",["Intl-enumeration"],[],
      "intlCatalogDisplayZone","076b7f88f9f86e6fdc0c11684daf0955bd692a87d7e4e476470bf313ee282f31"],
    ["ListFormat/prototype/resolvedOptions/caching.js",["Intl.ListFormat"],[],
      "intlSnapshot","095844782432fac610f7e56520803d2e1f2ba35160e7976f173d9ddac895516c"],
    ["ListFormat/prototype/resolvedOptions/type.js",["Intl.ListFormat"],["propertyHelper.js"],
      "intlSnapshotProperty","659429abff2ae5c65bef86ccac142833729945efe63e88090ed063aa73b8ca6b"],
  ]) {
    const path = "test/intl402/" + leaf;
    const row = {path,sha256,flags:[],features,includes,harness:["assert.js","sta.js",...includes],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    assert.throws(()=>route({...row,sha256:"0".repeat(64)},profile));
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files,read:()=>"/*---*/0;"};
  const [currency,sort,zone,fresh,specific] = receipts;
  const {summary} = coverage(inventory,[fresh,specific],[currency,sort,zone]);
  assert.deepEqual(summary.snapshotData,{files:1,variants:2});
  assert.deepEqual(summary.catalogData,{files:0,variants:0});
  assert.equal(summary.divergences.files,3);
  for (const r of [currency,sort,zone]) {
    assert.throws(()=>coverage(inventory,[r]),/reserved catalog/);
    assert.throws(()=>coverage(inventory,[],[{...r,profile:"intlCatalogDisplayHelper"}]));
    assert.throws(()=>coverage(inventory,[{...r,profile:"positive"}]));
  }
  assert.equal(coverage(inventory,[fresh]).summary.snapshotData.files,0);
  assert.throws(()=>coverage(inventory,[{...fresh,profile:specific.profile}]));
  assert.throws(()=>coverage(inventory,[{...specific,profile:fresh.profile}]));
});

test("derived sort compares the same locale settings in both modes", () => {
  const path = "test/intl402/Collator/subclassing.js", profile = "intlSubclassMethod";
  const sha256 = "bb2eba0cf6ef95b50b62e5517749ca975a5c022103f7bb436fa659f15d51d6ff";
  const row = {path,sha256,flags:[],features:[],includes:["compareArray.js"],
    harness:["assert.js","sta.js","compareArray.js"],phase:"positive",type:null,modes:["sloppy","strict"]};
  route(row,profile);
  const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
  const evidence = {path,profile,sha256,modes:row.modes};
  assert.deepEqual(coverage(inventory,[evidence]).summary.subclassData,{files:1,variants:2});
  assert.throws(()=>coverage(inventory,[{...evidence,profile:"intlSubclassCompare"}]));
  assert.throws(()=>route({...row,includes:[]},profile));
});

test("the hour cycle does not require either optional preference", () => {
  for (const [name,feature,sha256] of [
    ["hourcycle",false,"ab8ee2541c2e2cba74b8c38be7eea57f90cdbd58be1e3ac8c50a6f04851f19b0"],
    ["casefirst",true,"abb926d4d19763f5a4bf6169b2d156714c8300aac95b73b185026a259eac4449"],
    ["numeric",true,"1b2f6279e7c2187178a129266f020cece44c1a4e0099c27ddeec46ed8cfb90e0"]
  ]) {
    const profile = feature?"intlPreferenceFeature":"intlPreference";
    const path = "test/intl402/Locale/constructor-options-"+name+"-valid.js";
    const row = {path,sha256,flags:[],features:["Intl.Locale"],includes:[],harness:["assert.js","sta.js"],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
    const proof = {path,profile,sha256,modes:row.modes};
    assert.equal(coverage(inventory,[proof]).summary.preferenceSupport.files,Number(feature));
    assert.throws(()=>coverage(inventory,[{...proof,profile:"positive"}]));
    assert.throws(()=>route(row,feature?"intlPreference":"intlPreferenceFeature"));
  }
});

test("constructor locale data count binds the service, profile and features", () => {
  const profile = "intlConstructorLocales";
  const path = "test/intl402/Segmenter/constructor/constructor/locales-valid.js";
  const sha256 = "b251beefe9f9ab299820090bede72f096ae1bbc89851575114d941c22bb4b2c3";
  const row = {path,sha256,flags:[],features:["Intl.Segmenter","Array.prototype.includes"],includes:[],
    harness:["assert.js","sta.js"],phase:"positive",type:null,modes:["sloppy","strict"]};
  route(row,profile);
  const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
  const proof = {path,profile,sha256,modes:row.modes};
  assert.deepEqual(coverage(inventory,[proof]).summary.constructorLocaleData,{files:1,variants:2});
  assert.throws(()=>coverage(inventory,[{...proof,profile:"positive"}]));
  assert.throws(()=>route({...row,features:["Intl.Segmenter"]},profile));
  assert.throws(()=>route({...row,sha256:""},profile));
});

test("subclass result stability excludes the structural Locale check", () => {
  for (const [service,sha256] of [
    ["Locale","8fcd38fa11710ee9f989e20073c352c2c2b916c0b50cea078a6b56c1addb146c"],
    ["Segmenter","fd706c9f2cd2b33b78e28dfd9c6ea04a2ce56d0ba8358c5ad4a08374b4684ec8"],
  ]) {
    const array = service === "Segmenter";
    const profile = array ? "intlSubclassCompare" : "intlSubclass";
    const path = "test/intl402/" + service + (array ? "/constructor/constructor" : "") + "/subclassing.js";
    const includes = array ? ["compareArray.js"] : [];
    const row = {path,sha256,flags:[],features:["Intl." + service],includes,
      harness:["assert.js","sta.js",...includes],phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
    const proof = {path,profile,sha256,modes:row.modes};
    const {summary} = coverage(inventory,[proof]);
    assert.equal(summary.subclassData.files,Number(array));
    assert.throws(()=>coverage(inventory,[{...proof,profile:"positive"}]));
    assert.throws(()=>route({...row,harness:[]},profile));
  }
});

test("paired option comparisons require stable data only for date and number results", () => {
  for (const [leaf,sha256,stable] of [
    ["NumberFormat/constructor-options-toobject.js","033f9254291f8d045a0769deb5231059389e1dc255d6fe05bb57df9eb060a2f9",1],
    ["DateTimeFormat/constructor-options-toobject.js","eaaabc923ff3ca664a3b023aa31edcb7374195e6cc313b07586a251d8fd05b93",1],
    ["RelativeTimeFormat/constructor/constructor/options-toobject.js","4dd08910a018149e49abf2d4767e5d628dbd22a2dc29890cc47270653f71b04a",0],
  ]) {
    const path = "test/intl402/" + leaf, profile = "intlOptionBox";
    const row = {path,sha256,flags:[],features:stable ? [] : ["Intl.RelativeTimeFormat"],includes:[],
      harness:["assert.js","sta.js"],phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
    const proof = {path,profile,sha256,modes:row.modes};
    const {summary} = coverage(inventory,[proof]);
    assert.deepEqual(summary.boxStability,{files:stable,variants:2*stable});
    assert.throws(()=>coverage(inventory,[{...proof,profile:"positive"}]));
    assert.throws(()=>route({...row,features:["Reflect"]},profile));
  }
});

test("only the default year field uses the date pattern premise", () => {
  const files = new Map(), receipts = [];
  for (const [service,profile,sha256] of [
    ["Collator","intlEmptyOptions","758a142c427460dcc9aae55f366e61d140399d85579e4fa778b47accec24f711"],
    ["DateTimeFormat","intlEmptyOptionsYear","94bc66c7b79995efedc2e8b71b2cc83118402a362c50f3ca88f11e825c57c951"],
  ]) {
    const path = "test/intl402/" + service + "/default-options-object-prototype.js";
    const row = {path,sha256,flags:[],features:[],includes:[],harness:["assert.js","sta.js"],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    assert.throws(()=>route({...row,sha256:""},profile));
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files,read:()=>"/*---*/0;"};
  assert.deepEqual(coverage(inventory,receipts).summary.yearData,{files:1,variants:2});
  assert.equal(coverage(inventory,receipts.slice(0,1)).summary.yearData.files,0);
  assert.throws(()=>coverage(inventory,[{...receipts[1],profile:"intlEmptyOptions"}]));
});

test("the numbering system catalog stays on the runtime with all 78 keys", () => {
  const path = "test/intl402/DurationFormat/constructor-options-numberingSystem-valid.js";
  const profile = "intlCatalogEntry";
  const sha256 = "678b6b59557a096c7f753c979fe6425bff23e6f049c49a38d7246c2a066abbf5";
  const row = {path,sha256,flags:[],features:["Intl.DurationFormat"],includes:[],
    harness:["assert.js","sta.js"],phase:"positive",type:null,modes:["sloppy","strict"]};
  route(row,profile);
  for (const tag of [profile,"positive"]) {
    const item = {row,profile:tag,source:""};
    assert.equal(ordinaryScript(item),false);
    assert.throws(()=>observe(item,new Map()),/pinned ICU data/);
  }
  const inventory = {files:new Map([[path,row]]),read:()=>"/*---*/0;"};
  const {summary} = coverage(inventory,[{path,sha256,profile,modes:row.modes}]);
  assert.deepEqual(summary.numberingSystems,{node:"v26.15.1",files:1,observations:2});
  assert.deepEqual(summary.catalogData,{files:1,variants:2});
});

test("the advertised catalogs and English resolution require pinned data in both modes", () => {
  const files = new Map(), receipts = [];
  for (const [leaf,features,includes,profile,sha256] of [
    ["NumberFormat/prototype/format/numbering-systems.js",[],["testIntl.js"],
      "intlSystemDigits","950e64611362f51b4eea467e544aac96b6be134b6db623b33578a70f846036a3"],
    ["NumberFormat/prototype/resolvedOptions/resolved-numbering-system-unicode-extensions-and-options.js",[],[],
      "intlNumeral","76404d83cf394d06b0f675c51d381842daf9f95296f33dc9cc42a4c4f265b843"],
    ["Intl/supportedValuesOf/calendars-accepted-by-DateTimeFormat.js",
      ["Intl-enumeration","Array.prototype.includes"],["testIntl.js"],
      "intlCatalogEntryHelper","75dc87ea2909cd52e969b085f3030a6006596521b9f9b9f36c78e85865396081"],
    ["Intl/supportedValuesOf/calendars.js",
      ["Intl-enumeration","Intl.Locale","Array.prototype.includes"],["compareArray.js"],
      "intlCatalogShape","f80a61a232d4ab01b3127894c06976a7d5bf679371d51abd3b3449f85c03ecf0"],
  ]) {
    const path = "test/intl402/" + leaf;
    const row = {path,sha256,flags:[],features,includes,harness:["assert.js","sta.js",...includes],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    for (const mutation of [{sha256:"0".repeat(64)},{harness:["assert.js"]},{modes:["strict"]}])
      assert.throws(()=>route({...row,...mutation},profile));
    files.set(path,row);
    receipts.push({path,sha256,profile,modes:row.modes});
  }
  const inventory = {files,read:()=>"/*---*/0;"};
  const {summary} = coverage(inventory,receipts);
  assert.deepEqual(summary.numeralData,{files:1,variants:2});
  assert.deepEqual(summary.systemDigits,{files:1,variants:2});
  assert.deepEqual(summary.numberingSystems,{node:"v26.15.1",files:2,observations:4});
  for (const {path,profile} of receipts.slice(0,2))
    assert.equal(ordinaryScript({row:files.get(path),profile}),false);
  assert.deepEqual(summary.catalogData,{files:2,variants:4});
  for (const receipt of receipts) {
    assert.throws(()=>coverage(inventory,[{...receipt,profile:"intlLocaleInfo"}]));
    assert.throws(()=>coverage(inventory,[{...receipt,modes:["strict"]}]));
  }
});

test("region search evidence cannot promote the two hour cycle disagreements", () => {
  const files = new Map(), receipts = [];
  for (const [name,sha256] of [
    ["getCalendars/region-override","f8fb896aac15ccfaac09c66e224859d84d4a80f5ab8e7c00b9e86e8341784cb5"],
    ["getHourCycles/subdivision-region","97664a5ba052bc6d39e1fa1a6189c06447e34c5235710ff91d01ba156e20112d"],
    ["getHourCycles/region-priority","9d49da1acfee4a7fc86ad72a562e583ac9f9bf089bec7ae3e593d73e10afdb45"],
  ]) {
    const path = "test/intl402/Locale/prototype/" + name + ".js";
    const row = {path,sha256,flags:[],features:["Intl.Locale","Intl.Locale-info"],includes:[],
      harness:["assert.js","sta.js"],phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,"intlRegion");
    assert.throws(()=>route({...row,sha256:"0".repeat(64)},"intlRegion"));
    files.set(path,row);
    receipts.push({path,profile:"intlRegion",sha256,modes:row.modes});
  }
  const inventory = {files,read:()=>"/*---*/0;"}, [good,...different] = receipts;
  assert.deepEqual(coverage(inventory,[good]).summary.regionData,{files:1,variants:2});
  for (const proof of different) assert.throws(()=>coverage(inventory,[proof]));
  assert.throws(()=>coverage(inventory,[{...good,profile:"intlLocaleInfo"}]));
});

test("record observations separate locale data from properties of every permitted result", () => {
  const files = new Map(), receipts = [];
  for (const [leaf,features,profile,sha256] of [
    ["Locale/prototype/getTextInfo/output-object-keys.js",["Intl.Locale","Intl.Locale-info"],"intlProbeRecordData",
      "fee905ebab041ad9d97184b44011515c65debe9675255a74969658060572a916"],
    ["PluralRules/prototype/resolvedOptions/pluralCategories.js",["Array.prototype.includes"],"intlProbeRecord",
      "720b41793e3b251667ce19107134e16fb41c7637805b3668d325d3802aadf94d"],
  ]) {
    const path = "test/intl402/" + leaf;
    const includes = ["propertyHelper.js","compareArray.js"];
    const row = {path,sha256,flags:[],features,includes,harness:["assert.js","sta.js",...includes],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    assert.throws(()=>route({...row,includes:includes.toReversed()},profile));
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files,read:()=>"/*---*/0;"}, [data,independent] = receipts;
  assert.deepEqual(coverage(inventory,receipts).summary.recordData,{files:1,variants:2});
  assert.deepEqual(coverage(inventory,[independent]).summary.recordData,{files:0,variants:0});
  assert.throws(()=>coverage(inventory,[{...data,profile:"intlProbeRecord"}]));
  assert.throws(()=>coverage(inventory,[{...independent,profile:"intlProbeRecordData"}]));
});

test("locale ordering can be proved independently of a nonempty result", () => {
  const files = new Map(), receipts = [];
  for (const [leaf,profile,sha256] of [
    ["output-array","intlLocaleInfoData","86873684eed707e05dea5090fcfc661d1edc77a79d120b96370383682377755f"],
    ["output-array-sorted","intlLocaleInfoCompare","9da185ea867c9b003be4a2186151186e07d1a60a68d200a5640a3eeca3176616"],
  ]) {
    const path = "test/intl402/Locale/prototype/getTimeZones/" + leaf + ".js";
    const includes = profile.endsWith("Compare") ? ["compareArray.js"] : [];
    const row = {path,sha256,flags:[],features:["Intl.Locale","Intl.Locale-info"],includes,
      harness:["assert.js","sta.js",...includes],phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    assert.throws(()=>route({...row,features:["Intl.Locale"]},profile));
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files, read:()=>"/*---*/0;"};
  const [data,ordered] = receipts;
  assert.deepEqual(coverage(inventory,receipts).summary.localeNonempty,{files:1,variants:2});
  assert.deepEqual(coverage(inventory,[ordered]).summary.localeNonempty,{files:0,variants:0});
  assert.throws(()=>coverage(inventory,[{...data,profile:"intlLocaleInfo"}]));
  assert.throws(()=>coverage(inventory,[{...ordered,profile:data.profile}]));
  assert.throws(()=>coverage(inventory,[],[],[data]));
});

test("list separators belong to the exact locale profiles and observed modes", () => {
  const files = new Map(), receipts = [];
  const profile = "intlListRender";
  for (const [kind,sha256] of [
    ["format/en-us-default","a4dfd9decab63e995c389e7a4377478bcffcf7b4e2507c8a147910c549019892"],
    ["formatToParts/es-es-long","4ca76daf619bfd36fa031de5f078034104a48b693b6da2e026f26a95d2e035c2"],
  ]) {
    const path = "test/intl402/ListFormat/prototype/" + kind + ".js";
    const row = {path,sha256,flags:[],features:["Intl.ListFormat"],includes:[],harness:["assert.js","sta.js"],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    assert.throws(()=>route({...row,features:[]},profile));
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files, read:()=>"/*---*/0;"};
  const both = coverage(inventory,receipts).summary;
  assert.deepEqual(both.listPatterns,{files:2,variants:4});
  assert.deepEqual(both.decimalRounding,{files:0,variants:0});
  assert.deepEqual(both.localeAvailability,{files:0,variants:0});
  const [one] = receipts;
  assert.throws(()=>coverage(inventory,[{...one,profile:"intlDecimalRound"}]));
  assert.throws(()=>coverage(inventory,[{...one,modes:["sloppy"]}]));
  assert.throws(()=>coverage(inventory,[],[one]));
  assert.throws(()=>coverage(inventory,[],[],[one]));
});

test("decimal rounding premises require complete observations in both modes", () => {
  const files = new Map(), receipts = [];
  const profile = "intlDecimalRound";
  for (const [label,features,sha256] of [
    ["rounding-increment-1",["Intl.NumberFormat-v3"],"611c5889fe7b3d9fab70e3a3571456c541f9208e68238725d979e2ebb8c6eac5"],
    ["significant-digits",[],"61807ceb4c036f32456673d77ff46d76682668dc07078be1110383302efc42f3"],
  ]) {
    const path = "test/intl402/NumberFormat/prototype/format/format-" + label + ".js";
    const row = {path,sha256,flags:[],features,includes:["testIntl.js"],harness:["assert.js","sta.js","testIntl.js"],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    assert.throws(()=>route({...row,features:features.length ? [] : ["Intl.NumberFormat-v3"]},profile));
    assert.throws(()=>route({...row,harness:["assert.js","sta.js"]},profile));
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files, read:()=>"/*---*/0;"};
  const both = coverage(inventory,receipts).summary;
  assert.deepEqual(both.decimalRounding,{files:2,variants:4});
  assert.deepEqual(both.localeAvailability,{files:0,variants:0});
  assert.deepEqual(coverage(inventory,receipts.slice(1)).summary.decimalRounding,{files:1,variants:2});
  const [one] = receipts;
  assert.throws(()=>coverage(inventory,[{...one,profile:"intlDigitCoercion"}]));
  assert.throws(()=>coverage(inventory,[{...one,modes:["strict"]}]));
  assert.throws(()=>coverage(inventory,[],[one]));
  assert.throws(()=>coverage(inventory,[],[],[one]));
});

test("locale support premises are counted only for complete paired observations", () => {
  const files = new Map(), receipts = [];
  for (const [path,profile,sha256] of [
    ["test/intl402/PluralRules/supportedLocalesOf/main.js","intlAvailable",
      "ddd5e1ff0d02c637da4af67cf47dabf32824f8f58582506d5cd40a0f148b2036"],
    ["test/intl402/default-locale-is-supported.js","intlAvailableHelper",
      "e75270b02d25cba9a8eaa0d7949a1634772f301712ac572dbdbee1f99f53b94a"],
  ]) {
    const includes = profile === "intlAvailableHelper" ? ["testIntl.js"] : [];
    const row = {path,sha256,flags:[],features:[],includes,harness:["assert.js","sta.js",...includes],
      phase:"positive",type:null,modes:["sloppy","strict"]};
    route(row,profile);
    files.set(path,row);
    receipts.push({path,profile,sha256,modes:row.modes});
  }
  const inventory = {files, read:()=>"/*---*/0;"};
  assert.deepEqual(coverage(inventory,receipts).summary.localeAvailability,{files:2,variants:4});
  assert.deepEqual(coverage(inventory,receipts.slice(1)).summary.localeAvailability,{files:1,variants:2});
  const [one] = receipts;
  assert.throws(()=>coverage(inventory,[{...one,profile:"intlAvailableHelper"}]));
  assert.throws(()=>coverage(inventory,[{...one,profile:"intlSupportedDefault"}]));
  assert.throws(()=>coverage(inventory,[{...one,modes:["strict"]}]));
  assert.throws(()=>coverage(inventory,[],[one]));
  assert.throws(()=>coverage(inventory,[],[],[one]));
});

test("Intl option reads are tied to the selected runtime and source", () => {
  for (const [path,features,sha256] of [
    [intlEmptyPluralPath,[],"0d8dbc7f575afcee750281c78dac24a78c82042667e80a883c5fdede3b60737d"],
    [intlResultOrderPath,["Intl.NumberFormat-unified"],"4a1fdc7882dc039108fdf5c45ed8bed9ab0b78cf5ac58c56b91dd4b29ac1ca58"],
    ["test/intl402/Locale/constructor-options-variants-valid.js",["Intl.Locale"],"3f636ca71f4f6a75e8f818b341707ac17ead7ba0e432c3a12877e3dd1cbdaf07"],
    ["test/intl402/Locale/getters-grandfathered.js",["Intl.Locale"],"ceeed7dae8982cff3e72b1e7dd4a1418f9d2bcea232db883eaf6364a73b7845a"],
    ["test/intl402/Locale/getters-missing.js",["Intl.Locale"],"c2240161788e4a0deffadaff24efc3c43cc031703b4999c9779d5270061ba5e3"],
    ["test/intl402/Locale/getters.js",["Intl.Locale"],"8e0b947b19c9ba9b376341462d97391acd7d570dd7143c4c9fcb9b2a2646a615"],
    [intlVariantsPath,["Intl.Locale"],"b2c1b4589959a1c94ab97ab3049489289a649ef9324e021541250063654a991f"],
    [intlLocalePath,["Intl.Locale","Intl.Locale-info"],"c2b93ea685d76e9d43a1dc4339b298323d1cf8809e1ddf66e2b9e20d07eab882"],
    [intlPluralOrderPath,["Intl.NumberFormat-v3"],"6f1c95fa4c37270f9033b0ecd55b6ebdf7b051f137143a75b4b62b31e53e5721"],
    [intlPluralPath,[],"a9c11b9c637581868c2cf4ac978c323942f15ad1ef3f8248f1bdd7273bd18644"],
  ]) {
    const profile = intlOptionRoute(path);
    const includes = path === intlPluralOrderPath ? ["compareArray.js","temporalHelpers.js"] : [];
    const row = {path,sha256,flags:[],modes:["sloppy","strict"],features,includes,
      phase:"positive",type:null,harness:["assert.js","sta.js",...includes]};
    route(row,profile);
    const inventory = { files:new Map([[path,row]]), read:()=>"/*---*/0;" };
    const evidence = {path,profile,sha256,modes:row.modes};
    const kernel = kernelLocale(profile);
    const {summary,rows} = coverage(inventory,kernel ? [] : [evidence],[],kernel ? [evidence] : []);
    assert.equal(summary.kernel.files,1);
    assert.equal(summary.kernel.variants,2);
    assert.equal(summary.unobserved.files,kernel ? 1 : 0);
    assert.equal(summary.totals.proved,kernel ? 0 : 1);
    assert.equal(rows[0].reason,kernel ? "No engine result" : profile);
    assert.deepEqual(summary.intlPlural,
      {node:"v26.15.1",files:kernel ? 0 : 1,observations:kernel ? 0 : 2});
    assert.throws(()=>coverage(inventory,kernel ? [evidence] : [],[],kernel ? [] : [evidence]));
    assert.throws(()=>coverage(inventory,[],[evidence]));
    assert.throws(()=>coverage(inventory,[],[],[{...evidence,profile:"intlOptions"}]));
    const wanted = [JSON.stringify([path,profile,"/*---*/","0;"])];
    assert.deepEqual(suggestionInputs(inventory,{proofOnly:true}),wanted);
    assert.deepEqual(suggestionInputs(inventory),kernelLocale(profile) ? [] : wanted);
    assert.equal(noDiagnostic.includes(path),kernelLocale(profile));
    assert.deepEqual(targets[profile],kernelLocale(profile) ? [] : [path]);
    for (const edit of [{sha256:""}, {flags:["noStrict"]}, {modes:["strict"]}, {harness:[]}, {features:["Reflect"]}])
      assert.throws(()=>route({...row,...edit},profile));
    assert.throws(()=>route(row,"intlOptions"));
    for (const kind of [profile,"positive"]) {
      const c = {row,profile:kind,source:""};
      assert.equal(ordinaryScript(c),false);
      assert.throws(()=>observe(c,new Map()),{name:"AssertionError"});
    }
  }
});
