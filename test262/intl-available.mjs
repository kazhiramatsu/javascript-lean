// ECMA-402 §9.2.9 consults the locale data once per requested tag.
// Collect only these environmental premises before the untouched run.
// Use traceIntlAvailable in a second clean realm to bind actual arguments.
import assert from "node:assert/strict";
import { checkIntlArray, intlServices } from "./intl-supported-lists.mjs";
import { supportShapeProfile } from "./intl-supported-shape.mjs";
import { resolveLocale } from "./intl-supported-default.mjs";

const direct = new Map([
  ["test/intl402/PluralRules/supportedLocalesOf/main.js", "PluralRules"],
  ["test/intl402/Collator/supportedLocalesOf/basic.js", "Collator"],
  ["test/intl402/DateTimeFormat/supportedLocalesOf/basic.js", "DateTimeFormat"],
  ["test/intl402/DurationFormat/supportedLocalesOf/basic.js", "DurationFormat"],
  ["test/intl402/ListFormat/constructor/supportedLocalesOf/basic.js", "ListFormat"],
  ["test/intl402/NumberFormat/supportedLocalesOf/basic.js", "NumberFormat"],
  ["test/intl402/RelativeTimeFormat/constructor/supportedLocalesOf/basic.js", "RelativeTimeFormat"],
  ["test/intl402/Segmenter/constructor/supportedLocalesOf/basic.js", "Segmenter"],
]);
const single = "test/intl402/default-locale-is-supported.js";
const both = "test/intl402/supportedLocalesOf-default-locale-and-zxx-locale.js";
const roster = ["Collator", "NumberFormat", "DateTimeFormat", "PluralRules",
  "RelativeTimeFormat", "ListFormat"];
const excluded = "zxx";

export function availabilityProfile(path) {
  if (direct.has(path)) return "intlAvailable";
  if (path === single || path === both) return "intlAvailableHelper";
  return supportShapeProfile(path);
}

export function availabilityMetadata(row,profile) {
  const {path} = row;
  assert.equal(availabilityProfile(path),profile,path);
  const service = direct.get(path) ?? path.split("/")[2];
  const feature = ["DurationFormat","ListFormat","RelativeTimeFormat","Segmenter"].includes(service);
  const includes = profile === "intlAvailableHelper" ? ["testIntl.js"] :
    profile === "intlSupportedShape" ? ["propertyHelper.js"] :
    profile === "intlSupportedSpecific" ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.features,row.includes,row.flags,row.modes,row.harness],
    ["positive",null,feature ? ["Intl." + service] : [],includes,[],["sloppy","strict"],
      ["assert.js","sta.js",...includes]],path);
}

export function preflightIntlAvailable(ctx, path) {
  const owner = direct.get(path);
  assert.ok(owner || path === single || path === both, path);
  const data = [];
  for (const service of owner ? [owner] : roster) {
    const ctor = ctx.Intl[service];
    const tag = new ctor().resolvedOptions().locale;
    assert.equal(typeof tag, "string", path);
    checkIntlArray(ctx, ctx.Intl.getCanonicalLocales(tag), [tag], path);
    const pair = path !== single;
    if (pair) {
      assert.notEqual(tag, excluded, path);
      checkIntlArray(ctx, ctx.Intl.getCanonicalLocales(excluded), [excluded], path);
    }
    for (const matcher of path === both ? ["lookup", "best fit"] : ["best fit"]) {
      // Explicit best fit in the preflight, even if omitted in the source.
      const opts = {localeMatcher: matcher};
      const positive = ctor.supportedLocalesOf([tag], opts);
      checkIntlArray(ctx, positive, [tag], path);
      const negative = pair ? ctor.supportedLocalesOf([excluded], opts) : null;
      if (pair) checkIntlArray(ctx, negative, [], path);
      data.push({service, tag, matcher, pair, positive: Array.from(positive),
        negative: pair ? Array.from(negative) : null});
    }
  }
  return data;
}

export function traceIntlAvailable(ctx, script, path) {
  const rows = preflightIntlAvailable(ctx, path);
  const seen = new Set();
  let count = 0;
  const begin = ctor => {
    const service = ctor.name;
    const visits = rows.filter(row => row.service === service);
    let locale, position = 0;
    const restore = resolveLocale(ctx, ctor, path, tag => {
      assert.equal(locale, undefined, path);
      assert.equal(tag, visits[position]?.tag, path);
      locale = tag;
    });
    return {
      restore,
      invoke(args, call) {
        if (service === "DateTimeFormat" && direct.has(path) && position === 1) {
          assert.equal(locale, undefined, path);
          assert.equal(args.length, 0, path);
          ++position;
          const out = call();
          checkIntlArray(ctx, out, [], path);
          assert.ok(!seen.has(out), path);
          seen.add(out);
          return out;
        }
        const row = visits[position++];
        assert.equal(row, rows[count++], path);
        assert.ok(row && locale === row.tag, path);
        assert.equal(args.length, path === both ? 2 : 1, path);
        if (path === both) {
          assert.equal(Object.getPrototypeOf(args[1]), ctx.Object.prototype, path);
          assert.deepEqual(Reflect.ownKeys(args[1]), ["localeMatcher"], path);
          assert.equal(args[1].localeMatcher, row.matcher, path);
        }
        const requested = row.pair ? [locale, excluded] : [locale];
        checkIntlArray(ctx, args[0], requested, path);
        const out = call();
        checkIntlArray(ctx, args[0], requested, path);
        assert.notEqual(out, args[0], path);
        assert.ok(!seen.has(out), path);
        seen.add(out);
        checkIntlArray(ctx, out, [locale], path);
        locale = undefined;
        return out;
      },
      finish() {
        assert.equal(position, visits.length +
          Number(service === "DateTimeFormat" && direct.has(path)), path);
        assert.equal(locale, undefined, path);
      },
    };
  };
  const service = direct.get(path);
  if (service) {
    const ctor = ctx.Intl[service];
    const desc = Object.getOwnPropertyDescriptor(ctor, "supportedLocalesOf");
    assert.equal(typeof desc?.value, "function", path);
    const hook = begin(ctor);
    const value = new Proxy(desc.value, {
      apply(fn, target, args) {
        assert.equal(target, ctor, path);
        return hook.invoke(args, () => Reflect.apply(fn, target, args));
      },
    });
    try {
      Object.defineProperty(ctor, "supportedLocalesOf", {...desc, value});
      assert.equal(script.runInContext(ctx, {timeout: 1500}), undefined, path);
      hook.finish();
    } finally {
      Object.defineProperty(ctor, "supportedLocalesOf", desc);
      hook.restore();
    }
  } else {
    intlServices(ctx, script, path, begin);
  }
  assert.equal(count, rows.length, path);
  return rows;
}
