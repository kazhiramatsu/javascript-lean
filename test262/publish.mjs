import assert from "node:assert/strict";
import { decoratorProfile } from "./decorator-groups.mjs";
import { diagnosticProfile, diagnosticReason } from "./diagnostics.mjs";
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { intlLocalePath, intlVariantsPath, intlGetterOrderPath, kernelLocalePaths } from "./intl-native.mjs";
import { shadowOrdinaryPath, shadowConfigPath } from "./shadow-ordinary.mjs";
import { shadowExportPath } from "./shadow-export.mjs";
import { usingConstantDifference } from "./using-constant-difference.mjs";
import { disposeDifference } from "./async-dispose.mjs";
import { evalPaths, evalDifferences } from "./eval-arguments.mjs";
import { superSequencePath } from "./sm-super-sequence.mjs";
import { superOrderPath } from "./sm-super-order.mjs";
import { classLabelDifferences } from "./class-labels.mjs";
import { globalBridgeDifferencePaths } from "./global-bridge-difference.mjs";
import { fallbackRealm } from "./intl-fallback.mjs";
import { repeatedMonth } from "./temporal-repeated-month.mjs";
import { zoneConflict } from "./temporal-zone-conflict.mjs";
import { timeConflict } from "./temporal-time-designator.mjs";
import { derivedConflict } from "./function-class-throw.mjs";
import { isoConflict } from "./temporal-iso-resolution.mjs";
import { emptyEraConflict } from "./temporal-era-validation.mjs";
import { fallbackConflict } from "./temporal-calendar-fallback.mjs";
import { wideDuration } from "./temporal-duration-limit.mjs";
import { concatStepPath } from "./iterator-concat.mjs";
import { regExpBufferDifferences, regExpBufferMessage } from "./regexp-buffer-review.mjs";
import { legacyRegExpDifferences } from "./regexp-legacy-review.mjs";
import { regExpLegacyAccessRevision } from "./regexp-legacy-access.mjs";
import { allDatePaths, legacyDatePaths } from "./date-reentry.mjs";
import { reentryPaths, reentryMessage } from "./iterator-reentry.mjs";
import { bindingPath, typedPath } from "./binding-resolution.mjs";
import { uninitializedDelete, deleteMessage } from "./delete-reference.mjs";
import { coveredPath } from "./import-covered.mjs";
import { unaryPath } from "./import-unary.mjs";
import { cyclePath } from "./import-cycle.mjs";
import { proposalProfile } from "./iterator-unavailable.mjs";
import { concatLimit, project, rejectedClosePath } from "./inventory.mjs";
import { regExpPairDiagnostic } from "./regexp-pair-edition.mjs";
import { stringDiagnostic } from "./string-edition.mjs";
import { changedProperty, propertyObservation } from "./property-proof.mjs";
import { environmentChange } from "./assignment-env.mjs";
import { keyProfile } from "./key-conversion.mjs";
import { publicationPath, publishedKey } from "./eval-publication.mjs";
import { evalSpreadPath } from "./call-eval-spread.mjs";
import { annexNestedPath } from "./annex-local-alias.mjs";
import { exportedResource } from "./module-resource.mjs";
import { typedImmutableUint8Profile } from "./typed-immutable-uint8.mjs";
import { uint8LimitDifference, uint8LimitPaths } from "./uint8-limit-difference.mjs";
import { stackAccessProfile, stackAccessDiagnostic } from "./stack-access.mjs";
import { emptySharedPath } from "./buffer-slice-difference.mjs";
import { atomicLockFreePath } from "./atomic-lock-free-difference.mjs";
import { atomicCapturedProfile, atomicCapturedPaths } from "./atomic-captured.mjs";
import { atomicRevalidateDifference } from "./atomic-revalidate.mjs";
import { smTypedIntegrityProfile } from "./sm-typed-integrity.mjs";
import { smTypedSealProfile } from "./sm-typed-seal.mjs";
import { withResizeDifference } from "./typed-with-resize.mjs";
import { regionPath } from "./species-region.mjs";
import { tailPositionPath } from "./tail-position.mjs";
import { callTailPath } from "./call-tail.mjs";
import { tailPath } from "./template-tail.mjs";
import { mathSumProfile, mathSumObservation } from "./math-sum.mjs";
import { sumPath, sumObservation } from "./sum-precise.mjs";
import { variantPath, variantField, variantBrandPath } from "./intl-variants.mjs";
import { regionInfoDifference, intlRegionMessage } from "./intl-region.mjs";
import { serviceDifference, serviceMessage, catalogZoneDifference } from "./intl-catalog-display.mjs";
import { intlTagAliasProfile, intlTagAliasDifferenceMessage } from "./intl-tag-alias.mjs";
import { intlDurationMixedSite } from "./intl-duration-mixed.mjs";
import { intlPluralBigIntDifferenceSite } from "./intl-plural-exact.mjs";
import { intlPluralDecimalDifferenceSite } from "./intl-plural-decimal-difference.mjs";
import { intlLocaleDirectionDifferenceSite } from "./intl-locale-direction.mjs";
import { intlLocaleNumeralsDifferenceSite } from "./intl-locale-numerals.mjs";
import { intlLocaleLookupResolveSite } from "./intl-locale-lookup-difference.mjs";
import { intlCaseListSite } from "./intl-case-list.mjs";
import { intlDurationSplitSite } from "./intl-duration-split.mjs";
import { intlDurationPrecisionSite } from "./intl-duration-clock.mjs";
import { intlDurationSeparatorSite } from "./intl-duration-digital.mjs";
import { intlDateOffsetDifferenceSite, intlDateOffsetDifferenceMessage } from "./intl-date-offset-difference.mjs";
import { unicodeAliasDifference, aliasMessage } from "./intl-unicode-keys.mjs";
import { intlKeywordDifferenceSite, intlKeywordDifferenceMessage } from "./intl-keyword-difference.mjs";
import { catalogZoneMessage } from "./intl-catalog-zone-difference.mjs";
import { firstDayDifference, firstDayMessage } from "./intl-firstday-difference.mjs";
import { regExpSetFoldPath, regExpSetFoldMessage } from "./regexp-set-fold.mjs";
import { unicodeGap } from "./identifiers.mjs";
import { proxyWithDiagnostics } from "./proxy-with.mjs";
import { throwTypeDiagnostics } from "./throw-type.mjs";
import { deferredCallPath, deferredSyntaxError } from "./deferred-call.mjs";
import { orderDifference, orderConflicts } from "./deferred-order.mjs";
import { deferredDifference } from "./deferred-native.mjs";
import { exportConflict, exportMessage } from "./source-native.mjs";
import { linkDiagnostics, superPath, superMessage } from "./modules.mjs";
import { differenceMetadata, format, percent } from "./coverage.mjs";
import { graph, outcomeGraph, outcomes } from "./graph.mjs";
import { compositionGraph, compositionHistory } from "./composition-progress.mjs";

function table(name, data) {
  const lines = [
    "| " + name + " | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |",
    "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
  ];
  for (const [key, t] of Object.entries(data)) {
    lines.push(`| ${key} | ${format(t.proved)} | ${format(t.remaining)} | ${format(t.files)} | ${percent(t.proved, t.files)} | ${format(t.provedVariants)} | ${format(t.variants)} |`);
  }
  return lines;
}

// Keep every page readable on GitHub as the proof set grows. The grouping
// matches the runner and the offline inventory so each row is traceable.
export function sourcePages(summary, rows) {
  const grouped = Object.groupBy(rows.filter(r => r.status === "proved"), r => r.reason);
  const pages = [];
  for (const profile of Object.keys(grouped).sort()) {
    assert.match(profile, /^[a-zA-Z][a-zA-Z0-9]+$/);
    const all = grouped[profile];
    for (let i = 0; i < all.length; i += 400) {
      const group = all.slice(i, i + 400);
      const range = format(i + 1) + "–" + format(i + group.length);
      const file = "proved-" + profile + "-" + (i / 400 + 1) + ".md";
      const lines = [
        "# " + profile + " · " + range + " of " + format(all.length), "",
        "[Test262 proof coverage](coverage.md#proved-files) · [Proof profiles](../../test262/README.md#what-lean-proves)", "",
        "| Source | Expected outcome | Modes |", "| --- | --- | --- |",
      ];
      for (const r of group) {
        const path = r.path.split("/").map(encodeURIComponent).join("/").replaceAll("(", "%28").replaceAll(")", "%29");
        const url = "https://github.com/tc39/test262/blob/" + summary.revision + "/" + path;
        const title = r.path.slice(5).replaceAll("&", "&amp;").replaceAll("<", "&lt;")
          .replaceAll(">", "&gt;").replaceAll("|", "&#124;").replaceAll("`", "&#96;")
          .replaceAll("[", "&#91;").replaceAll("]", "&#93;");
        lines.push("| [<code>" + title + "</code>](" + url + ") | " + outcomes[r.phase] +
          " | " + r.modes.join(", ") + " |");
      }
      const variants = group.reduce((n, r) => n + r.modes.length, 0);
      pages.push({ file, profile, range, count: group.length, variants, body: lines.join("\n") + "\n" });
    }
  }
  assert.equal(pages.reduce((t, p) => t + p.count, 0), summary.totals.proved);
  assert.equal(pages.reduce((t, p) => t + p.variants, 0), summary.totals.provedVariants);
  return pages;
}

export function moduleTable({moduleOutcomes, modes}) {
  if (!moduleOutcomes || !modes.module?.required) return [];
  const columns = ["matched","disagreements","unobserved","diagnostics","unchecked"];
  const lines = [
    "## Module evidence", "",
    "Each [Module goal](../../test262/README.md#module-graphs) counts once. " +
      "Only matching outcomes earn coverage. [Engine differences and diagnostics](differences.md) " +
      "have separate receipts. The last column counts roots with no receipt.", "",
    "| Expected outcome | Match | Disagreement | No engine result | Diagnostic | Unchecked |",
    "| --- | ---: | ---: | ---: | ---: | ---: |",
  ];
  const totals = columns.map(() => 0);
  function append(label,counts) {
    lines.push("| " + label + " | " + counts.map(format).join(" | ") + " |");
  }
  for (const [phase,label] of Object.entries(outcomes)) {
    const group = moduleOutcomes[phase];
    if (!group) continue;
    append(label,columns.map((key,i) => {
      assert.ok(Number.isSafeInteger(group[key]) && group[key] >= 0);
      totals[i] += group[key];
      return group[key];
    }));
  }
  assert.equal(totals[0],modes.module.proved);
  assert.equal(totals.reduce((n,m) => n + m,0),modes.module.required);
  append("All " + format(modes.module.required) + " modules",totals);
  lines.push("");
  return lines;
}

export function historyTable(series) {
  return [
    "## History", "",
    "The graph shows every milestone from the [empty baseline](https://github.com/kazhiramatsu/javascript-lean/tree/d968d78f258a9185299d39c8c2e409f7fe196a61) through the latest result. " +
      "The [first Test262 proofs](https://github.com/kazhiramatsu/javascript-lean/commit/91e0993d95abdcd6e54548f98126c94c911d80c8) landed on December 27, 2026 (JST). Each step represents a distinct set of checked paths and modes. Dates use Japan Standard Time. Earlier dates come from the first main-branch commit that included each milestone. New milestones use the date of the reviewed report.", "",
    "| # | Date (JST) | Milestone | Proved files | Proved variants |", "| ---: | --- | --- | ---: | ---: |",
    ...series.points.map((p, i) => `| ${i} | ${p.date} | ${p.label} | ${format(p.proved)} | ${format(p.provedVariants)} |`), "",
  ];
}

export function markdown(summary, series, pages) {
  const { totals, revision, fixtures, sections, phases, modes, pending } = summary;
  const upstream = "https://github.com/tc39/test262/";
  const root = upstream + "tree/" + revision + "/test";
  const ordered = Object.entries(sections).sort((a, b) => b[1].files - a[1].files);
  const lines = [
    "# Test262 proof coverage", "",
    "![File counts by milestone and section](progress.svg)", "",
    "Lean and Node.js agreed in every required mode for **" + format(totals.proved) + " of " + format(totals.files) +
      " files** (" + percent(totals.proved, totals.files) + "). " +
      "The " + format(totals.remaining) + " remaining files include unselected tests and unsupported features.", "",
    "The [pinned suite](" + root + ") includes staging and Intl402. " +
      format(fixtures) + " fixtures are dependencies. Node observations do not earn proof credit. " +
      "See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.", "",
    ...(summary.regionData?.files ? [
      "**" + format(summary.regionData.files) + " files** (" + format(summary.regionData.variants) +
      " variants) need distinct reference data for the region search. " +
      "The [region checks](../../test262/intl-region.mjs) inspect those references separately.", "",
    ] : []),
    ...(summary.signPatterns?.files ? [
      "**" + format(summary.signPatterns.files) + " files** (" + format(summary.signPatterns.variants) +
      " variants) assume [locale symbols and sign patterns](../../lean/ObjectIntlSignLocale.lean) " +
      "for de-DE, en-US, ja-JP, ko-KR and zh-TW. The host checks the patterns with independent numbers.", "",
    ] : []),
    ...(summary.exponentData?.files ? [
      "**" + format(summary.exponentData.files) + " files** (" + format(summary.exponentData.variants) +
      " variants) use the [scientific and engineering notation data](../../lean/ObjectIntlExponentNotation.lean) for decimal and exponent separators and exponent signs.", "",
    ] : []),
    ...(summary.compactData?.files ? [
      "**" + format(summary.compactData.files) + " files** (" + format(summary.compactData.variants) +
      " variants) use the [compact notation data](../../lean/ObjectIntlCompactProfile.lean) for five locales. The theorem assumes these affixes, exponent thresholds and punctuation. Host replays check the same fixtures and all 26 calls per file.", "",
    ] : []),
    ...(summary.groupingData?.files ? [
      "**" + format(summary.groupingData.files) + " files** (" + format(summary.groupingData.variants) +
      " variants) use finite [grouping data](../../lean/ObjectIntlGroupingRender.lean) for English, German and Indian formatting. The host checks grouping widths, punctuation and compact suffixes.", "",
    ] : []),
    ...(summary.testOptionsData?.files ? [
      "**" + format(summary.testOptionsData.files) + " files** (" + format(summary.testOptionsData.variants) +
      " variants) require checked collation defaults, optional key support or date and time pattern constraints for testOption.", "",
    ] : []),
    ...(summary.prototypeTaintData?.files ? [
      "**" + format(summary.prototypeTaintData.files) + " files** (" + format(summary.prototypeTaintData.variants) +
      " variants) use a verified short canonical default locale and stable lookup results when the setter probes call Intl constructors.", "",
    ] : []),
    ...(summary.sanctionedFormatData?.files ? [
      "**" + format(summary.sanctionedFormatData.files) + " file** (" + format(summary.sanctionedFormatData.variants) +
      " variants) checks all sanctioned unit pairs assuming that the default locale keeps the integer part intact and supplies a nonempty unit part. A separate formatToParts pass checks these assumptions.", "",
    ] : []),
    ...(summary.currencyBaseData?.files ? [
      "**" + format(summary.currencyBaseData.files) + " files** (" + format(summary.currencyBaseData.variants) +
      " variants) check currency conversion and missing options with the native default locale restricted to the validated language-tag grammar.", "",
    ] : []),
    ...(summary.generatorGc?.files ? [
      "**" + format(summary.generatorGc.files) + (summary.generatorGc.files === 1 ? " file" : " files") +
      "** (" + format(summary.generatorGc.variants) + " variants) with explicit garbage collection. " +
      "The proofs assume collection preserves all reachable state, including closures, arguments and suspended frames. The iteration case also assumes dynamic compilation of the accepted functions. A dedicated child calls the host collector.", "",
    ] : []),
    ...(summary.dateMirrorData?.files ? [
      "**" + format(summary.dateMirrorData.files) + " file** (" + format(summary.dateMirrorData.variants) +
      " variants) requires finite current times and a time zone registry with no identifier or alias named `invalid`. Both conditions are checked on the pinned host.", "",
    ] : []),
    ...(summary.dateStylePatternData?.files ? [
      "**" + format(summary.dateStylePatternData.files) + " files** (" + format(summary.dateStylePatternData.variants) +
      " variants) depend on best fit retaining the requested day period, fractional second precision or time zone name. Fresh formatters check that condition in each realm.", "",
    ] : []),
    ...(summary.arrayNumberStability?.files ? [
      "**" + format(summary.arrayNumberStability.files) + " files** (" + format(summary.arrayNumberStability.variants) +
      " variants) compare array and direct numeric rendering under a stable response for identical requests.", "",
    ] : []),
    ...(summary.bracedPower?.files ? [
      "**" + format(summary.bracedPower.files) + " files** (" + format(summary.bracedPower.variants) +
      " variants) require exact Math.pow(2, 24) and room for braced Unicode escapes with 16,777,216 leading zeroes.", "",
    ] : []),
    ...(summary.pointBulkCapacity?.files ? [
      "**" + format(summary.pointBulkCapacity.files) + " file** (" + format(summary.pointBulkCapacity.variants) +
      " variants) assumes exact Math.pow(2, 15) and capacity for 49,152 arguments and 98,304 UTF-16 units. " +
      "Both bulk calls are checked in each mode.", "",
    ] : []),
    ...(summary.guardedSpelling?.files ? [
      "**" + format(summary.guardedSpelling.files) + " file** (" + format(summary.guardedSpelling.variants) +
      " variants) checks the RegExp source used in string addition and traces the assertions inside all five guarded calls.", "",
    ] : []),
    ...(summary.legacyObjectDates?.files ? [
      "**" + format(summary.legacyObjectDates.files) + " files** (" + format(summary.legacyObjectDates.variants) +
      " variants) check the invalid parse of [object Object] and trace getYear and setYear under UTC.", "",
    ] : []),
    ...(summary.localeUnits?.files ? [
      "**" + format(summary.localeUnits.files) + " files** (" + format(summary.localeUnits.variants) +
      " variants) test omitted arguments and reverse comparison across 34 localeCompare calls per mode under an explicit unit-scale premise.", "",
    ] : []),
    ...(summary.forcedIndexPowers?.files ? [
      "**" + format(summary.forcedIndexPowers.files) + " file** (" + format(summary.forcedIndexPowers.variants) +
      " variants) checks Math.pow at (2, 54) and (2, 53) before coercing a replacement cursor, applying ToLength and advancing it by one.", "",
    ] : []),
    ...(summary.pastEndPowers?.files ? [
      "**" + format(summary.pastEndPowers.files) + " file** (" + format(summary.pastEndPowers.variants) +
      " variants) uses exact exponentiation at 2 ** 32 before walking the out-of-range RegExp cursors in both modes.", "",
    ] : []),
    ...(summary.negativeIndexPowers?.files ? [
      "**" + format(summary.negativeIndexPowers.files) + " file** (" + format(summary.negativeIndexPowers.variants) +
      " variants) checks negative lastIndex with exact Math.pow at (2, 32) and (2, 40). Both values are checked in the test realm.", "",
    ] : []),
    ...(summary.durationHourWidth?.files ? [
      "**" + format(summary.durationHourWidth.files) + " file** (" + format(summary.durationHourWidth.variants) +
      " variants) assumes stable default locale data without forced two-digit hours. Both modes check the hour width before running.", "",
    ] : []),
    ...(summary.durationFormatPatterns?.files ? [
      "**" + format(summary.durationFormatPatterns.files) + " files** (" + format(summary.durationFormatPatterns.variants) +
      " variants) assume consistent number and list formatting in en, the colon for numeric times and exact 10 to the ninth power when fractional composition requires it.", "",
    ] : []),
    ...(summary.durationPatternParts?.files ? [
      "**" + format(summary.durationPatternParts.files) + " files** (" + format(summary.durationPatternParts.variants) +
      " variants) assume consistent number and list formatting in en, at most 65,536 parts per number, the colon for numeric times and exact 10 to the ninth power when fractional composition requires it.", "",
    ] : []),
    ...(summary.durationClock?.files ? [
      "**" + format(summary.durationClock.files) + " files** (" + format(summary.durationClock.variants) +
      " variants) assume consistent number and list formatting in en, the colon for numeric times and exact 10 to the ninth power.", "",
    ] : []),
    ...(summary.durationZero?.files ? [
      "**" + format(summary.durationZero.files) + " file** (" + format(summary.durationZero.variants) +
      " variants) assumes consistent number and list formatting in en, the same numbering system and no mandatory two-digit hours.", "",
    ] : []),
    ...(summary.durationTemporal?.files ? [
      "**" + format(summary.durationTemporal.files) + " files** (" + format(summary.durationTemporal.variants) +
      " variants) use Temporal duration conversion and consistent formatting patterns. One compares part arrays with at most 65,536 parts per formatted number. Two use a parts helper on strings and also have a separate equality check.", "",
    ] : []),
    ...(summary.durationComponents?.files ? [
      "**" + format(summary.durationComponents.files) + " files** (" + format(summary.durationComponents.variants) +
      " variants) assume consistent formatting in en or es with Latin digits, one-digit hours, a colon clock separator, ungrouped small numbers and preserved list order.", "",
    ] : []),
    ...(summary.dateTemporalEra?.files ? [
      "**" + format(summary.dateTemporalEra.files) + " files** (" + format(summary.dateTemporalEra.variants) +
      " variants) check the first era part or its absence for six Temporal values, both singly and in ranges.", "",
    ] : []),
    ...(summary.dateTemporalOverlap?.files ? [
      "**" + format(summary.dateTemporalOverlap.files) + " files** (" + format(summary.dateTemporalOverlap.variants) +
      " variants) compare Date and Temporal projections across seven formatter settings for single values and equal ranges.", "",
    ] : []),
    ...(summary.dateTemporalStyle?.files ? [
      "**" + format(summary.dateTemporalStyle.files) + " files** (" + format(summary.dateTemporalStyle.variants) +
      " variants) check 120 calls per mode for single and combined styles on five Temporal inputs, conditional on the selected en-US patterns and Pacific/Apia support.", "",
    ] : []),
    ...(summary.dateTemporalZone?.files ? [
      "**" + format(summary.dateTemporalZone.files) + " files** (" + format(summary.dateTemporalZone.variants) +
      " variants) compare single and range formatting of plain Temporal values against reference controls in a UTC host, with Pacific/Apia specified explicitly.", "",
    ] : []),
    ...(summary.dateTemporalLongDay?.files ? [
      "**" + format(summary.dateTemporalLongDay.files) + " files** (" + format(summary.dateTemporalLongDay.variants) +
      " variants) verify the availability guard and long weekday comparisons against the UTC legacy date.", "",
    ] : []),
    ...(summary.lunarDangiYear?.files ? [
      "**" + format(summary.lunarDangiYear.files) + " files** (" + format(summary.lunarDangiYear.variants) +
      " variants) check Dangi related years through Temporal and Intl with the same UTC anchors.", "",
    ] : []),
    ...(summary.dateLunarCompare?.files ? [
      "**" + format(summary.dateLunarCompare.files) + " files** (" + format(summary.dateLunarCompare.variants) +
      " variants) compare UTC calendar fields in 12 calendars over 101 January seeds. The proof assumes the shared calendar and presentation data described by the model.", "",
    ] : []),
    ...(summary.dateKind?.files ? [
      "**" + format(summary.dateKind.files) + " files** (" + format(summary.dateKind.variants) +
      " variants) check mixed Temporal and numeric date ranges, including conversion order before a TypeError.", "",
    ] : []),
    ...(summary.dateZoned?.files ? [
      "**" + format(summary.dateZoned.files) + " files** (" + format(summary.dateZoned.variants) +
      " variants) check direct ZonedDateTime rejection and toLocaleString under the pinned default locale.", "",
    ] : []),
    ...(summary.dateCalendar?.files ? [
      "**" + format(summary.dateCalendar.files) + " files** (" + format(summary.dateCalendar.variants) +
      " variants) cover Temporal range type and calendar errors. The two calendar cases assume Japanese calendar support and a Gregorian default.", "",
    ] : []),
    ...(summary.datePlain?.files ? [
      "**" + format(summary.datePlain.files) + " files** (" + format(summary.datePlain.variants) +
      " variants) check six time zone name styles on Plain values under observed en-US, UTC and numeric pattern conditions.", "",
    ] : []),
    ...(summary.dateFraction?.files ? [
      "**" + format(summary.dateFraction.files) + " files** (" + format(summary.dateFraction.variants) +
      " variants) compare the same clipped time within one formatter and assume consistent parts for that time.", "",
    ] : []),
    ...(summary.dateCollapse?.files ? [
      "**" + format(summary.dateCollapse.files) + " files** (" + format(summary.dateCollapse.variants) +
      " variants) assume the English range pattern scan stops before comparing milliseconds. Preflight checks UTC and visible collapse on a separate pair.", "",
    ] : []),
    ...(summary.dateUpdate?.files ? [
      "**" + format(summary.dateUpdate.files) + " files** (" + format(summary.dateUpdate.variants) +
      " variants) assume a UTC clock with room for a date update. Both endpoint orders use the mutated Date value.", "",
    ] : []),
    ...(summary.mathRange?.files ? [
      "**" + format(summary.mathRange.files) + " files** (" + format(summary.mathRange.variants) +
      " variants) check both endpoint conversions and the result type independently of localized output.", "",
    ] : []),
    ...(summary.mathNaN?.files ? [
      "**" + format(summary.mathNaN.files) + " file** (" + format(summary.mathNaN.variants) +
      " variants) requires the observed locale to supply the checked NaN parts.", "",
    ] : []),
    ...(summary.intrinsicOptions?.files ? [
      "**" + format(summary.intrinsicOptions.files) + " files** (" + format(summary.intrinsicOptions.variants) +
      " variants) check null-prototype locale options under explicit locale and collation conditions.", "",
    ] : []),
    ...(summary.compareData?.files ? [
      "**" + format(summary.compareData.files) + " files** (" + format(summary.compareData.variants) +
      " variants) require stable default collation on the tested strings, verified on fresh collators.", "",
    ] : []),
    ...(summary.segmentWalkData?.files ? [
      "**" + format(summary.segmentWalkData.files) + " files** (" + format(summary.segmentWalkData.variants) +
      " variants) check independent Segmenter iterators on one-unit ASCII boundaries.", "",
    ] : []),
    ...(summary.segmentEdgeData?.files ? [
      "**" + format(summary.segmentEdgeData.files) + " files** (" + format(summary.segmentEdgeData.variants) +
      " variants) depend on the number of spans at the requested segment granularities. Preflight checks these conditions for the default locale.", "",
    ] : []),
    ...(summary.segmentOffsetData?.files ? [
      "**" + format(summary.segmentOffsetData.files) + " file** (" + format(summary.segmentOffsetData.variants) +
      " variants) depends on the segmentation of `a c` in the default locale. Preflight checks the span lengths for all four calls.", "",
    ] : []),
    ...(summary.segmentStringData?.files ? [
      "**" + format(summary.segmentStringData.files) + " files** (" + format(summary.segmentStringData.variants) +
      " variants) depends on the first word boundary of the converted strings for English. Preflight checks those widths.", "",
    ] : []),
    ...(summary.pluralFrench?.files ? [
      "The French plural selection proof assumes the CLDR 48 category rule for six rounded values. In a separate probe, Node.js v26.15.1 omits both fraction fields from compact `resolvedOptions()`. The Script checks the selected categories.", "",
    ] : []),
    ...(summary.pluralData?.files ? [
      "**" + format(summary.pluralData.files) + " files** (" + format(summary.pluralData.variants) +
      " variants) derive the order of cardinal plural categories in seven languages and two English range results under CLDR 48 rules. Both modes probe the required categories and English range entry.", "",
    ] : []),
    ...(summary.localeDirection?.files ? [
      "**" + format(summary.localeDirection.files) + " files** (" + format(summary.localeDirection.variants) +
      " variants) check script direction and maximization assuming the indicated CLDR 48 script metadata and absence of a likely-subtag mapping for the long language tag.", "",
    ] : []),
    ...(summary.localeLookup?.files ? [
      "**" + format(summary.localeLookup.files) + " files** (" + format(summary.localeLookup.variants) +
      " variants) depend on the locale data used for fallback and collation. A preflight checks the " +
      "required prefix or best-fit matches and data rows. Ordering of the collation list is proved for " +
      "arbitrary permitted data and is excluded from this count.", "",
    ] : []),
    ...(summary.localeLikely?.files ? [
      "**" + format(summary.localeLikely.files) + " files** (" + format(summary.localeLikely.variants) +
      " variants) check likely subtags under the CLDR 49 rows used by the proof. The preflight and a separate trace cover 318 assertions in each Script mode. " +
      "Node.js 26.15.1 minimizes und-CW to pap. Node.js 25.2.1 leaves it unchanged, although both maximize it to pap-Latn-CW.", "",
    ] : []),
    ...(summary.localeLegacy?.files ? [
      "**" + format(summary.localeLegacy.files) + " file** (" + format(summary.localeLegacy.variants) +
      " variants) checks 266 assertions on grandfathered locale identifiers using explicit CLDR 49 data assumptions.", "",
    ] : []),
    ...(summary.collatorKeys?.files ? [
      "**" + format(summary.collatorKeys.files) + " files** (" + format(summary.collatorKeys.variants) +
      " variants) check Collator keyword resolution with a separate trace of all 59 assertions per mode. Node.js 26 handles caseFirst, numeric and collation overrides.", "",
    ] : []),
    ...(summary.legacyMatchReads?.files ? [
      "**" + format(summary.legacyMatchReads.files) + " files** (" + format(summary.legacyMatchReads.variants) +
      " variants) trace 20 legacy RegExp properties after each of five Intl constructions and require the absence of $*.", "",
    ] : []),
    ...(summary.collatorSorts?.files ? [
      "**" + format(summary.collatorSorts.files) + " files** (" + format(summary.collatorSorts.variants) +
      " variants) compare the stable sort order obtained from bound, direct and localeCompare calls. The cross-instance proof requires compatible signs for the 5,202 pairs used by the controls.", "",
    ] : []),
    ...(summary.collatorEqual?.files ? [
      "**" + format(summary.collatorEqual.files) + " file** (" + format(summary.collatorEqual.variants) +
      " variants) check positive zero on 27 pairs of distinct, canonically equivalent strings.", "",
    ] : []),
    ...(summary.collatorPunct?.files ? [
      "**" + format(summary.collatorPunct.files) + " files** (" + format(summary.collatorPunct.variants) +
      " variants) check explicit punctuation options, three locale defaults and 18 comparisons under measured weights and result magnitudes.", "",
    ] : []),
    ...(summary.collatorData?.files ? [
      "**" + format(summary.collatorData.files) + " files** (" + format(summary.collatorData.variants) +
      " variants) compare 1,877 ordered pairs per mode for alphabet, phonebook and search profiles.", "",
    ] : []),
    ...(summary.collatorFilter?.files ? [
      "**" + format(summary.collatorFilter.files) + " file** (" + format(summary.collatorFilter.variants) +
      " variants) check stable filter results across four locales and four search sensitivities.", "",
    ] : []),
    ...(summary.collatorRequested?.files ? [
      "**" + format(summary.collatorRequested.files) + " files** (" + format(summary.collatorRequested.variants) +
      " variants) check numeric and case-first preferences, with and without explicit options.", "",
    ] : []),
    ...(summary.collatorIgnored?.files ? [
      "**" + format(summary.collatorIgnored.files) + " file** (" + format(summary.collatorIgnored.variants) +
      " variants) check repeated sorts and ignored keys under 6,525 measured comparison signs per mode.", "",
    ] : []),
    ...(summary.collatorResolved?.files ? [
      "**" + format(summary.collatorResolved.files) + " file** (" + format(summary.collatorResolved.variants) +
      " variants) check the descriptors on the resolved settings of an Intl.Collator instance, including restoration and deletion in the property helper.", "",
    ] : []),
    ...(summary.localeCasing?.files ? [
      "**" + format(summary.localeCasing.files) + " files** (" + format(summary.localeCasing.variants) +
      " variants) check 56 locale-specific string conversions per mode against the Unicode 17 case tables.", "",
    ] : []),
    ...(summary.localeCaseDotted?.files ? [
      "**" + format(summary.localeCaseDotted.files) + " file** (" + format(summary.localeCaseDotted.variants) +
      " variants) check 141 Lithuanian casing assertions per mode, including the combining marks between each soft-dotted character and a dot above.", "",
    ] : []),
    ...(summary.numberFormatAgreement?.files ? [
      "**" + format(summary.numberFormatAgreement.files) + " files** (" + format(summary.numberFormatAgreement.variants) +
      " variants) compare formatting across primitive methods, bound functions and array callbacks for 42 settings per mode.", "",
    ] : []),
    ...(summary.bigDecimalAgreement?.files ? [
      "**" + format(summary.bigDecimalAgreement.files) + " files** (" + format(summary.bigDecimalAgreement.variants) +
      " variants) check exact BigInt formatting with the English and German symbols and grouping.", "",
    ] : []),
    ...(summary.numberStyleDigits?.files ? [
      "**" + format(summary.numberStyleDigits.files) + " files** (" + format(summary.numberStyleDigits.variants) +
      " variants) check the two fraction-digit options across currency and notation settings.", "",
    ] : []),
    ...(summary.roundingModeErrors?.files ? [
      "**" + format(summary.roundingModeErrors.files) + " file** (" + format(summary.roundingModeErrors.variants) +
      " variants) checks each failure stage and the original exception identity for NumberFormat rounding options.", "",
    ] : []),
    ...(summary.dateSystems?.files ? [
      "**" + format(summary.dateSystems.files) + " files** (" + format(summary.dateSystems.variants) +
      " variants) check both supported calendar and numbering-system options after locale filtering.", "",
    ] : []),
    ...(summary.systemChoice?.files ? [
      "**" + format(summary.systemChoice.files) + " files** (" + format(summary.systemChoice.variants) +
      " variants) check numbering system selection, casing and precedence", "",
    ] : []),
    ...(summary.systemDigits?.files ? [
      "**" + format(summary.systemDigits.files) + " file** (" + format(summary.systemDigits.variants) +
      " variants) checks all 78 decimal numbering systems with ten digit values each.", "",
    ] : []),
    ...(summary.roundInput?.files ? [
      "**" + format(summary.roundInput.files) + " files** (" + format(summary.roundInput.variants) +
      " variants) check fraction and significant-digit rounding on strings and converted numbers.", "",
    ] : []),
    ...(summary.roundMatrix?.files ? [
      "**" + format(summary.roundMatrix.files) + " file** (" + format(summary.roundMatrix.variants) +
      " variants) checks all 42 combinations of rounding priority and digit options.", "",
    ] : []),
    ...(summary.plainNumberFormatting?.files ? [
      "**" + format(summary.plainNumberFormatting.files) + " files** (" + format(summary.plainNumberFormatting.variants) +
      " variants) exercise decimal strings, signed zero and percent scaling with English locale data.", "",
    ] : []),
    ...(summary.plainSpecialFormatting?.files ? [
      "**" + format(summary.plainSpecialFormatting.files) + " files** (" + format(summary.plainSpecialFormatting.variants) +
      " variants) check non-finite English output, regular expression searches and argument coercion.", "",
    ] : []),
    ...(summary.speedFormatting?.files ? [
      "**" + format(summary.speedFormatting.files) + " files** (" + format(summary.speedFormatting.variants) +
      " variants) verify speed unit formatting and the relationship between text and parts under checked locale data.", "",
    ] : []),
    ...(summary.speedSpacing?.files ? [
      "**" + format(summary.speedSpacing.files) + " files** (" + format(summary.speedSpacing.variants) +
      " variants) check Japanese and Traditional Chinese speed formats with sampled separators.", "",
    ] : []),
    ...(summary.inertExtensionKeys?.files ? [
      "**" + format(summary.inertExtensionKeys.files) + " files** (" + format(summary.inertExtensionKeys.variants) +
      " variants) compare ignored Unicode extensions against base requests", "",
    ] : []),
    ...(summary.precisionPartFields?.files ? [
      "**" + format(summary.precisionPartFields.files) + " files** (" + format(summary.precisionPartFields.variants) +
      " variants) check percent scaling and precision in number parts", "",
    ] : []),
    ...(summary.numberSpanSources?.files ? [
      "**" + format(summary.numberSpanSources.files) + " files** (" + format(summary.numberSpanSources.variants) +
      " variants) track number range collapse and part origins", "",
    ] : []),
    ...(summary.rebuildNumberParts?.files ? [
      "**" + format(summary.rebuildNumberParts.files) + " file** (" + format(summary.rebuildNumberParts.variants) +
      " variants) rebuild formatted numbers from their parts", "",
    ] : []),
    ...(summary.numberResolvedFields?.files ? [
      "**" + format(summary.numberResolvedFields.files) + " file** (" + format(summary.numberResolvedFields.variants) +
      " variants) inspect default number format descriptors", "",
    ] : []),
    ...(summary.relativeResultFields?.files ? [
      "**" + format(summary.relativeResultFields.files) + " file** (" + format(summary.relativeResultFields.variants) +
      " variants) inspect relative time part descriptors", "",
    ] : []),
    ...(summary.dateDayPeriod?.files ? [
      "**" + format(summary.dateDayPeriod.files) + " files** (" + format(summary.dateDayPeriod.variants) +
      " variants) cover English day periods over 24 UTC hours and five transitions in each width.", "",
    ] : []),
    ...(summary.dateSubsecond?.files ? [
      "**" + format(summary.dateSubsecond.files) + " files** (" + format(summary.dateSubsecond.variants) +
      " variants) check English fractional seconds and the ordered UTC minute and second parts.", "",
    ] : []),
    ...(summary.dateSubsecondRange?.files ? [
      "**" + format(summary.dateSubsecondRange.files) + " files** (" + format(summary.dateSubsecondRange.variants) +
      " variants) check fractional seconds across ranges under an observed English separator policy.", "",
    ] : []),
    ...(summary.durationDigital?.files ? [
      "**" + format(summary.durationDigital.files) + " files** (" + format(summary.durationDigital.variants) +
      " variants) assume en with Latin digits, unpadded hours, a colon separator, short day labels and the two-element unit pattern.", "",
    ] : []),
    ...(summary.numeralData?.files ? [
      "**" + format(summary.numeralData.files) + " files** (" + format(summary.numeralData.variants) +
      " variants) assume [English numbering data](../../test262/README.md#english-numbering-data). " +
      "The harness checks the default system, support and shared formatting results where used.", "",
    ] : []),
    ...(summary.catalogData?.files ? [
      "**" + format(summary.catalogData.files) + " files** (" + format(summary.catalogData.variants) +
      " variants) use [catalog data](../../test262/README.md#catalog-data). " +
      "These depend on the advertised identifiers, the services that accept them and the pinned helper data.", "",
    ] : []),
    ...(summary.aliasData?.files ? [
      "**" + format(summary.aliasData.files) + " files** (" + format(summary.aliasData.variants) +
      " variants) use [locale alias data](../../lean/Test262IntlTagAlias.lean) for the first replacement " +
      "of `lud` and the current CLDR 48 replacement of `est`. The engine checks the selected values before replay.", "",
    ] : []),
    ...(summary.transformGrammar?.files ? [
      "**" + format(summary.transformGrammar.files) + " files** (" + format(summary.transformGrammar.variants) +
      " variants) assume the [RFC 6497 field grammar](https://www.rfc-editor.org/rfc/rfc6497#section-2.2). " +
      "Lean also [checks the printed UTS #35 form](../../lean/ObjectIntlTransformDifference.lean), " +
      "which rejects 22 inputs accepted by the helper and the engine.", "",
    ] : []),
    ...(summary.languageData?.files ? [
      "**" + format(summary.languageData.files) + " files** (" + format(summary.languageData.variants) +
      " variants) use [finite CLDR 48 tables](../../lean/Test262IntlTagBase.lean) for language tags, " +
      "likely subtags and canonical region replacements.", "",
    ] : []),
    ...(summary.preferenceSupport?.files ? [
      "**" + format(summary.preferenceSupport.files) + " files** (" + format(summary.preferenceSupport.variants) +
      " variants) require [optional Intl.Locale preferences](../../lean/Test262IntlPreference.lean). " +
      "The host checks the case order or numeric getter and preservation of its extension before running each Script.", "",
    ] : []),
    ...(summary.constructorLocaleData?.files ? [
      "**" + format(summary.constructorLocaleData.files) + " files** (" + format(summary.constructorLocaleData.variants) +
      " variants) check [constructor locale lists](../../lean/Test262IntlConstructorLocales.lean). " +
      "The proofs assume the observed support for the listed locales and the same choices of the default or " +
      "first supported locale for the two matchers on these inputs.", "",
    ] : []),
    ...(summary.subclassData?.files ? [
      "**" + format(summary.subclassData.files) + " files** (" + format(summary.subclassData.variants) +
      " variants) compare [Intl subclasses](../../lean/Test262IntlSubclass.lean) with their parent services. " +
      "The [callback comparisons](../../lean/Test262IntlSubclassMethod.lean) also use derived receivers. " +
      "Formatting, order, plural selection and segment boundaries are assumed stable for identical inputs.", "",
    ] : []),
    ...(summary.boxStability?.files ? [
      "**" + format(summary.boxStability.files) + " files** (" + format(summary.boxStability.variants) +
      " variants) compare [boxed and omitted options](../../lean/Test262IntlOptionBox.lean) " +
      "under stable locale data and, for DateTimeFormat, a stable default time zone.", "",
    ] : []),
    ...(summary.yearData?.files ? [
      "**" + format(summary.yearData.files) + " file** (" + format(summary.yearData.variants) +
      " variants) checks [omitted DateTimeFormat options](../../lean/Test262IntlEmptyOptions.lean) " +
      "assuming the default English pattern returns a stable own year field.", "",
    ] : []),
    ...(summary.snapshotData?.files ? [
      "**" + format(summary.snapshotData.files) + " files** (" + format(summary.snapshotData.variants) +
      " variants) check [fresh resolved option records](../../lean/Test262IntlSnapshot.lean) " +
      "with an en-US resolution premise for ListFormat, RelativeTimeFormat and Segmenter.", "",
    ] : []),
    ...(summary.recordData?.files ? [
      "**" + format(summary.recordData.files) + " files** (" + format(summary.recordData.variants) +
      " variants) use [locale data for Intl records](../../test262/README.md#locale-data-for-intl-records). " +
      "The checks require an en-US DisplayNames result or a defined text direction for en.", "",
    ] : []),
    ...(summary.localeNonempty?.files ? [
      "The [nonempty locale list](../../test262/README.md#nonempty-locale-lists) premise applies to **" +
      format(summary.localeNonempty.files) + " files** (" + format(summary.localeNonempty.variants) +
      " variants) on time zones and collations.", "",
    ] : []),
    ...(summary.listPatterns?.files ? [
      "For **" + format(summary.listPatterns.files) + " files** (" +
      format(summary.listPatterns.variants) + " variants) on [ListFormat](../../test262/README.md#list-patterns), " +
      "the proofs assume the measured separators for the English and Spanish input lists.", "",
    ] : []),
    ...(summary.decimalRounding?.files ? [
      "The total includes **" + format(summary.decimalRounding.files) + " files** (" +
      format(summary.decimalRounding.variants) + " variants) on [decimal rounding](../../test262/README.md#decimal-rounding). " +
      "Lean checks every decimal row. Digits, sign affixes and separators depend on measured locale data. " +
      "Each of the four numbering systems must be exercised.", "",
    ] : []),
    ...(summary.localeAvailability?.files ? [
      "Within these totals, **" + format(summary.localeAvailability.files) + " files** (" +
      format(summary.localeAvailability.variants) + " variants) on `supportedLocalesOf` require " +
      "[measured locale availability](../../test262/README.md#locale-availability). " +
      "The proofs derive filtering from the support of individual tags. The host supplies the locale data.", "",
    ] : []),
    ...([summary.temporal,summary.emoji17,summary.casePlane,summary.collatorResolution,summary.localeMinimize,summary.intlPlural,summary.numberingSystems,summary.upsert,summary.iteratorConcat,summary.immutable,summary.shadowRealm].some(s => s?.files) ? [
      "The totals combine several specification editions. The following profiles use a separate " +
      "native runtime. Other credited files use Node.js v25.2.1.", "",
      "| Native feature | Node.js | Files | Executions |", "| --- | --- | ---: | ---: |",
      ...[["Temporal",summary.temporal],["Map and WeakMap insertion",summary.upsert],
          ["Unicode 17 emoji strings",summary.emoji17],
          ["Collation option precedence",summary.collatorResolution],
          ["Locale minimization after adding likely subtags",summary.localeMinimize],
          ["Unicode 17 case mappings for all 65,536 UTF-16 code units",summary.casePlane],
          ["Intl numbering system resolution and catalogs including `tols`",summary.numberingSystems],
          ["Intl.PluralRules defaults, option reads and result order",summary.intlPlural],
          ["Iterator.concat",summary.iteratorConcat],
          ["ShadowRealm proposal (`--harmony-shadow-realm`)",summary.shadowRealm],
          ["Immutable ArrayBuffer proposal (`--js-immutable-arraybuffer`)",summary.immutable]].filter(([,s]) => s?.files)
        .map(([name,s]) => "| " + name + " | " + s.node + " | " + format(s.files) +
          " | " + format(s.observations) + " |"),
      "",
    ] : []),
    "## Sections", "",
    ...table("Section", Object.fromEntries(ordered.map(([key, counts]) =>
      ["[" + key + "](" + root + "/" + key + ")", counts]).concat([["**All files**", totals]]))), "",
    "## Expected outcomes", "",
    "![Proved share of files by expected outcome](outcomes.svg)", "",
    "Lean checked **" + format(summary.kernel.files) + " files** (" + format(summary.kernel.variants) +
      " mode variants) including those with a missing or differing engine result. " +
      "The table and milestone history count only files with a matching result in every required mode.", "",
    ...table("Outcome", Object.fromEntries(Object.entries(outcomes).map(([phase, name]) => [name, phases[phase]]))), "",
    ...(summary.composition?.files ? [
      "## Composed executions", "",
      "![Files with both a Test262 proof and a Flow execution](composition.svg)", "",
      "The [milestones](../../test262/composition-history.json) count proved files after parsing, " +
        "including module resolution. Parse rejections have their own proof below. " +
        "The [method](../../test262/README.md#composed-executions) explains the first six reconstructed points.", "",
      "For **" + format(summary.composition.files) + " files** (" + format(summary.composition.variants) +
        " mode variants), Lean also checked a [Flow stack machine execution](../../examples/flow/README.md#test262-script-agreement) " +
        "on the same source. Each file contributes once to the totals above.", "",
      "| Test262 profile | Files | Mode variants |", "| --- | ---: | ---: |",
      ...Object.entries(summary.composition.profiles).map(([label,n]) =>
        "| `" + label + "` | " + format(n.files) + " | " + format(n.variants) + " |"),
      ""] : []),
    ...(summary.earlyErrors?.files ? [
      "## Syntax errors before execution", "",
      "For **" + format(summary.earlyErrors.files) + " files** (" + format(summary.earlyErrors.variants) +
        " mode variants), Lean checked both the syntax violation and the " +
        "[VM halt](../../lean/FlowEarly.lean) on the same input. The evaluation plan cannot issue " +
        "a request or change state. These files count toward parse rejections only.", "",
      "| Test262 profile | Files | Mode variants |", "| --- | ---: | ---: |",
      ...Object.entries(summary.earlyErrors.profiles).map(([label,n]) =>
        "| `" + label + "` | " + format(n.files) + " | " + format(n.variants) + " |"),
      ""] : []),
    ...(summary.queue?.native.files ? [
      "## Promise queue semantics", "",
      "These [additional proofs](../../test262/README.md#promise-queue-semantics) share their sources with the conformance totals. " +
      "The first two obligations apply to the same files. The third checks a throwing getter during generator return.", "",
      "| Proof obligation | Files | Mode variants |", "| --- | ---: | ---: |",
      ...[["Native queue and rejection tracking",summary.queue.native],
        ["Independent callback rules",summary.queue.reactions],
        ["Async generator return and a throwing constructor getter",summary.queue.returnProtocol]]
        .map(([label,n]) => "| " + label + " | " + format(n.files) + " | " + format(n.variants) + " |"),
      "", "Separate [diagnostics](differences.md#separate-diagnostics) with verified callback rules and a residual rejection remain pending (" +
        format(summary.queue.diagnostics.files) + " " + (summary.queue.diagnostics.files === 1 ? "file" : "files") +
        "). [Scope of the reference interpreter](../../test262/README.md#promise-queue-semantics).", "",
    ] : []),
    "## Required modes", "",
    "| Mode | Proved | Remaining | Required |", "| --- | ---: | ---: | ---: |",
    ...Object.entries(modes).map(([key, m]) =>
      `| ${key} | ${format(m.proved)} | ${format(m.required - m.proved)} | ${format(m.required)} |`), "",
    ...moduleTable(summary),
    "## Pending files", "",
    "The first matching group determines the row. A test can require more than one new feature. " +
      "The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.", "",
    "| Group | Files |", "| --- | ---: |",
    ...Object.entries(pending).sort((a, b) => b[1] - a[1]).map(([key, n]) => "| " + key + " | " + format(n) + " |"), "",
    "## Engine disagreements", "",
    "Lean proves the expected outcome for **" + format(summary.divergences.files) +
      " additional files** (" + format(summary.divergences.variants) +
      " variants) where the pinned Node.js result differs. These remain pending in the chart and totals. " +
      "[Inspect the discrepancies](../../test262/README.md#engine-disagreements) or " +
      "[browse the affected files](differences.md).", "",
    "The [Lean-only cases](differences.md#no-engine-result) add **" + format(summary.unobserved.files) +
      " files** (" + format(summary.unobserved.variants) +
      " variants) for which the pinned engine provided no usable diagnostic. They also remain pending.", "",
    ...(summary.findings?.files ? ["[Separate diagnostics](differences.md#separate-diagnostics) cover **" +
      format(summary.findings.files) + " files** (" + format(summary.findings.variants) +
      " variants). These proofs explain a different edition or a remaining effect. The files stay pending.", ""] : []),
    ...historyTable(series),
    "## Proved files", "",
    "Each page lists complete sources for one proof profile. Links point to the pinned upstream files.", "",
    "| Profile | Source list | Files | Variants |", "| --- | --- | ---: | ---: |",
    ...pages.map(p => "| " + p.profile + " | [" + p.range + "](" + p.file + ") | " +
      format(p.count) + " | " + format(p.variants) + " |"), "",
  ];
  return lines.join("\n");
}

export function explorer(template, chart, rows, revision, byOutcome = "") {
  const files = rows.map(({ path, section, features, status, reason, phase, type, modes }) =>
    ({ path, section, features, status, reason, phase, type, modes }));
  const data = JSON.stringify({ revision, files }).replaceAll("<", "\\u003c");
  return template.replace("<!--graph-->", () => chart).replace("<!--outcomes-->", () => byOutcome)
    .replace("<!--inventory-->", () => data);
}

// Exercise the publication route for every pending observation before
// checking proofs. This returns no report and cannot supply a receipt.
export function checkDifferenceLinks({ separate, kernelOnly, diagnostics }) {
  for (const {row,profile} of separate) differenceMetadata(row,profile);
  const rows = [], summary = { revision: "preflight" };
  for (const [group,cases,reason] of [
    ["divergences", separate, "Engine disagreement"],
    ["unobserved", kernelOnly, "No engine result"],
    ["findings", diagnostics, null],
  ]) {
    const totals = summary[group] = { files: cases.length, variants: 0 };
    for (const { row, profile } of cases) {
      totals.variants += row.modes.length;
      rows.push({ ...row, status: "pending", reason: reason ?? diagnosticReason(profile) });
    }
  }
  const paths = new Set(rows.map(row => row.path));
  assert.equal(paths.size, rows.length, "duplicate pending source");
  for (const [,path] of differences(summary, rows).matchAll(/\/preflight\/([^)]+)\)/g)) {
    assert.ok(paths.delete(path), "duplicate or unknown link " + path);
  }
  assert.deepEqual([...paths], [], "pending sources without a link");
}

export function differences(summary, rows) {
  const affected = rows.filter(r => r.status === "pending" && r.reason === "Engine disagreement");
  assert.equal(affected.length, summary.divergences.files);
  assert.equal(affected.reduce((n,r) => n + r.modes.length, 0), summary.divergences.variants);
  const parsed = affected.filter(r => r.phase === "parse");
  const runtime = affected.filter(r => r.phase === "runtime");
  const resolution = affected.filter(r => r.phase === "resolution");
  const normal = affected.filter(r => r.phase === "positive");
  assert.equal(affected.length, parsed.length + runtime.length + resolution.length + normal.length);
  const link = "https://github.com/tc39/test262/blob/" + summary.revision + "/";
  const lines = ["# Test262 engine disagreements", "",
    "[Proof coverage](coverage.md) · [Method and reproduction](../../test262/README.md#engine-disagreements)", "",
    "All listed files stay pending. The CI checks the Lean proofs for every entry and replays each known engine disagreement.", "",
    "## Runtime", "",
    "| Upstream source | Mode | Expected and proved | Node.js |", "| --- | --- | --- | --- |"];
  for (const r of runtime) {
    assert.equal(r.path, "test/language/identifier-resolution/assign-to-global-undefined.js");
    lines.push("| [`assign-to-global-undefined.js`](" + link + r.path +
      ") | strict | ReferenceError | Normal completion with value 5 |");
  }
  lines.push("", "## Module resolution", "",
    "The test requires the host to load the dependency and detect its syntax error during resolution. " +
      "The pinned Node.js version rejects the entry module at parse time.", "",
    "| Upstream source | Mode | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
  for (const r of resolution) {
    assert.equal(r.path, "test/language/import/import-defer/errors/syntax-error/import-defer-of-syntax-error-fails.js");
    lines.push("| [`import-defer-of-syntax-error-fails.js`](" + link + r.path +
      ") | module | SyntaxError during resolution | SyntaxError during parsing |");
  }
  const receivers = normal.filter(r => r.path === superPath);
  if (receivers.length) {
    assert.equal(receivers.length, 1);
    lines.push("", "## Namespace as a super assignment receiver", "",
      "In [this module](" + link + superPath + "), `super.foo = 14` starts at a prototype without a setter. " +
      "[OrdinarySetWithOwnDescriptor](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinarysetwithowndescriptor) " +
      "reads the receiver's own descriptor. Lean derives the expected ReferenceError because the export is still uninitialized. " +
      "The pinned Node.js runtime links successfully and fails the assertion with `" + superMessage + "`.");
  }
  const deferredImports = normal.filter(r => deferredCallPath(r.path));
  if (deferredImports.length) {
    lines.push("", "## Dynamic deferred calls", "",
      "Node.js 25.2.1 stops at the parser. Each source has a separate positive Lean proof " +
      "for an uncalled function, a deferred namespace request, or a throwing specifier conversion. " +
      "The syntax error is the only engine observation. It provides no execution evidence.", "",
      "| Upstream source | Modes | Node.js parse error |", "| --- | --- | --- |");
    for (const r of deferredImports) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | `" + deferredSyntaxError + "` |");
    }
  }
  const deferred = normal.filter(r => deferredDifference(r.path));
  if (deferred.length) {
    lines.push("", "## Deferred module evaluation", "",
      "A [super assignment](../../lean/Test262ModuleDeferredRun.lean) reads the namespace receiver's own descriptor. " +
      "That query evaluates the dependency before a failed write. " +
      "Node.js 26.15.1 runs these static imports with `--js-defer-import-eval`.", "",
      "| Upstream source | Expected and proved | Node.js assertion failure |", "| --- | --- | --- |");
    for (const r of deferred) {
      const message = deferredDifference(r.path);
      assert.ok(message);
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | One evaluation | `" + message + "` |");
    }
  }
  const delivery = orderConflicts.moduleDeferredDelivery;
  const delivered = normal.filter(r => delivery.paths.includes(r.path));
  if (delivered.length) {
    lines.push("", "## Dynamic deferred requests from modules", "",
      "The functions inspect the evaluation log both before and after an ordinary namespace read. " +
      "One replaces Promise.prototype.then and checks that its counter stays at zero during the internal join. " +
      "Node.js rejects the dynamic request during module parsing with `" + delivery.message + "`.", "");
    for (const r of delivered) {
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
    }
  }
  const component = orderConflicts.moduleDeferredComponent;
  if (normal.some(r => r.path === component.path)) {
    lines.push("", "## Deferred dependency of a suspended cycle", "",
      "In the [two dynamic imports](" + link + component.path + "), B has run, but its cycle root A is suspended. " +
      "Under [the deferred evaluation proposal](https://tc39.es/proposal-defer-import-eval/), the middle module " +
      "must wait for A. The other sibling resolves the blocker, A resumes, then reading the missing property " +
      "runs D between the two middle events. Node.js 26.15.1 with the experimental flag reaches the middle " +
      "module early and runs D last. The comparison fails before the completion signal.", "",
      "Observed order was `" + component.actual.join(" → ") + "`.");
  }
  const identity = orderConflicts.moduleDeferredIdentity;
  if (normal.some(r => r.path === identity.path)) {
    lines.push("", "## Deferred namespace identity", "",
      "The [identity test](" + link + identity.path + ") compares the same namespace through two declarations, " +
      "a re-export and an awaited dynamic request. Lean also proves it is distinct from the eager namespace. " +
      "The baseline Node.js module parser stops at the first static deferred import with `" + identity.message +
      "`. No linking or dynamic call is attempted.");
  }
  const modules = normal.filter(r => r.modes.includes("module") && r.path !== superPath &&
    !exportedResource(r.path) && !deferredDifference(r.path) && !orderDifference(r.path));
  if (modules.length) {
    lines.push("", "## Re-exported bindings", "",
      "Lean resolves these imports to a single binding. Node.js throws a SyntaxError while linking. " +
      "The namespace cases follow the [current ParseModule rules]" +
      "(https://tc39.es/ecma262/multipage/ecmascript-language-scripts-and-modules.html#sec-parsemodule).", "",
      "| Upstream source | Modes | Expected and proved | Node.js diagnostic |", "| --- | --- | --- | --- |");
    for (const r of modules) {
      const message = r.path === exportConflict ? exportMessage : linkDiagnostics.get(r.path);
      assert.ok(message);
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | module | Normal completion | `" + message + "` |");
    }
  }
  const restrictions = normal.filter(r => throwTypeDiagnostics.has(r.path));
  if (restrictions.length) {
    lines.push("", "## Restricted function properties", "",
      "The [restricted properties](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-addrestrictedfunctionproperties) " +
      "share one `%ThrowTypeError%` per realm. The four accessors on this Node.js build have " +
      "different identities. Both modes reach the expected failed comparison.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of restrictions) {
      lines.push("| [`" + r.path.split("/").slice(-2).join("/") + "`](" + link + r.path +
        ") | " + r.modes.join(", ") + " | Normal completion with a shared intrinsic | Test262Error from assert.sameValue |");
    }
  }
  const bindings = normal.filter(r => proxyWithDiagnostics.has(r.path));
  if (bindings.length) {
    lines.push("", "## Object environment records", "",
      "These Scripts use `with`. The [object environment rules](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-object-environment-records) " +
      "check the property both when resolving the name and when reading or writing its value. " +
      "The runner checks the error identity, message and state at the failed assertion.", "",
      "| Upstream source | Mode | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of bindings) {
      const actual = r.path.endsWith("unscopables-inc-dec.js") ? "Two reads instead of one"
        : r.path.includes("binding-deleted") ? "Missing ReferenceError"
        : r.path.includes("compound-assign") ? "Changed has and unscopables order"
        : "Missing second has trap";
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | sloppy | Normal completion | Test262Error. " + actual + " |");
    }
  }
  const limit = normal.filter(r => r.path === concatLimit);
  if (limit.length) {
    assert.equal(limit.length, 1);
    lines.push("", "## Array concatenation", "",
      "At the safe-integer limit, reading the first indexed getter should throw. " +
      "The pinned Node.js build completes the call and the harness assertion fails.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |",
      "| [`arg-length-near-integer-limit.js`](" + link + concatLimit + ") | " + limit[0].modes.join(", ") +
      " | Normal completion after catching the getter exception | Test262Error from assert.throws |");
  }
  if (normal.some(r => r.path === shadowOrdinaryPath)) {
    lines.push("", "## ShadowRealm global-this binding", "",
      "The [global object test](" + link + shadowOrdinaryPath + ") assumes that the prototype of " +
      "`globalThis` is the realm's Object.prototype. With `--harmony-shadow-realm`, Node.js 25.2.1 " +
      "returns false on the first comparison in both modes. This is a disagreement with Test262. " +
      "[SetRealmGlobalObject](https://tc39.es/ecma262/#sec-setrealmglobalobject) allows a host to " +
      "supply a distinct global-this value. The observation alone does not identify the global object's prototype.");
  }
  if (normal.some(r => r.path === shadowExportPath)) {
    lines.push("", "## ShadowRealm export names", "",
      "The [importValue test](" + link + shadowExportPath + ") expects a TypeError for an object export name. " +
      "The [proposal](https://tc39.es/proposal-shadowrealm/#sec-shadowrealm.prototype.importvalue) " +
      "checks its type after converting the specifier. Node.js 25.2.1 with `--harmony-shadow-realm` " +
      "calls the name's toString method and propagates its exception. The observer checks the two " +
      "distinct exceptions and the conversion order in both Script modes.");
  }
  if (normal.some(r => r.path === usingConstantDifference)) {
    lines.push("", "## Assignment to an await using loop variable", "",
      "The [for-of test](" + link + usingConstantDifference + ") assigns to an immutable binding. " +
      "The proof derives a TypeError, awaits cleanup, and closes the iterator before rejection. " +
      "Node.js 25.2.1 silently ignores the write and fulfills the callback in both modes. " +
      "The original assertion reports a Test262Error through $DONE. The observer checks the exact " +
      "error and the absence of a return lookup. An independent control reads the binding after assignment.");
  }
  const disposal = normal.filter(r => r.path === disposeDifference);
  if (disposal.length) {
    assert.equal(disposal.length,1);
    lines.push("", "## Async iterator disposal", "",
      "The [disposal algorithm](https://tc39.es/ecma262/multipage/control-abstraction-objects.html#sec-asynciteratorprototype-asyncdispose) calls the iterator's return method with an empty argument list. " +
      "The pinned engine passes one explicit undefined. The receiver is correct and the promise fulfills. " +
      "The [upstream test](" + link + disposeDifference + ") fails its second assertion in " +
      disposal[0].modes.join(" and ") + " mode because arguments.length is 1.");
  }
  const paramEval = normal.filter(r => evalPaths.has(r.path));
  if (paramEval.length) {
    const asyncCalls = new Set(evalDifferences("asyncEvalParams"));
    lines.push("", "## Direct eval in a parameter initializer", "",
      "A declaration in direct eval conflicts with the implicit arguments binding. " +
      "The [parameter rules](../../test262/README.md#direct-eval-in-a-parameter-initializer) " +
      "cover ordinary, generator and async calls. Every source uses sloppy mode.", "",
      "| Upstream source | Expected and proved | Node.js |", "| --- | --- | --- |");
    for (const r of paramEval) {
      const result = asyncCalls.has(r.path)
        ? "The client calls `$DONE` twice" : "The harness reports a missing SyntaxError";
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | SyntaxError during initialization | " + result + " |");
    }
  }
  const dateSetters = normal.filter(r => allDatePaths.includes(r.path));
  if (dateSetters.length) {
    lines.push("", "## Date setters during argument conversion", "",
      "The year setter saves the time before calling `valueOf`. The callback writes " +
      "NaN or 36 hours after the epoch to the same receiver through `setTime`. " +
      "Both runtimes use the replacement when constructing the final date. Times are UTC.", "",
      "| Upstream source | Modes | Expected and proved | Node.js 25.2.1 | Node.js 26.15.1 |",
      "| --- | --- | --- | --- | --- |");
    for (const r of dateSetters) {
      const year = legacyDatePaths.includes(r.path) ? "1901" : "0001";
      const result = year + (r.path.endsWith("-invalid.js") ? "-01-01 00:00:00.000" : "-01-02 12:00:00.000");
      lines.push("| [`" + r.path.split("/").slice(-2).join("/") + "`](" + link + r.path +
        ") | " + r.modes.join(", ") + " | " + year + "-01-01 01:02:03.004 | " + result + " | " + result + " |");
    }
  }
  const sequence = normal.find(r => r.path === superSequencePath);
  if (sequence) {
    lines.push("", "## Super property assignment", "",
      "In [superPropOrdering.js](" + link + sequence.path + "), the right side of " +
      "`super[\"prop\"] = ruin()` severs the prototype link. " +
      "[Assignment evaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-assignment-operators-runtime-semantics-evaluation) " +
      "forms the reference before evaluating the right side, so the captured base still participates " +
      "in the write. Node.js 25.2.1 instead throws TypeError at this assignment in both modes.");
  }
  const superOrder = normal.find(r => r.path === superOrderPath);
  if (superOrder) {
    lines.push("", "## Super constructor lookup", "",
      "In [superCallOrder.js](" + link + superOrder.path + "), the argument to `super()` " +
      "sets the derived constructor’s prototype to null. [SuperCall evaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-super-keyword-runtime-semantics-evaluation) " +
      "selects the base before evaluating the arguments. Node.js 25.2.1 throws TypeError at the first " +
      "call in both modes, leaving the later class uninitialized. Moving the write after the call " +
      "allows the second argument-order assertion to run as a separate control.");
  }
  const labels = normal.filter(r => classLabelDifferences.includes(r.path));
  if (labels.length) {
    lines.push("", "## Class labels named arguments", "",
      "The [ContainsArguments rule](https://tc39.es/ecma262/2025/multipage/ecmascript-language-functions-and-classes.html#sec-static-semantics-containsarguments) " +
      "tests identifier references. Both scripts use arguments as a label. Node.js 25.2.1 rejects the first labelled loop at parse time. " +
      "A control with the label renamed executes the loops and assertions. Only the unmodified sources supply proof receipts.", "");
    for (const r of labels) lines.push("- [" + r.path.split("/").at(-1) + "](" + link + r.path + ") in " + r.modes.join(" and ") + " mode");
  }
  const declarations = normal.filter(r => globalBridgeDifferencePaths.includes(r.path));
  if (declarations.length) {
    lines.push("", "## Failed global declarations", "",
      "The model checks every declaration before installing bindings. Node.js 25.2.1 creates x before rejecting the next declaration. " +
      "For the non-configurable property it also raises SyntaxError where the specification requires TypeError. " +
      "The observer checks the new property descriptor, the exception and the remaining bindings in a second realm.", "");
    for (const r of declarations) lines.push("- [" + r.path.split("/").at(-1) + "](" + link + r.path + ") in " + r.modes.join(" and ") + " mode");
  }
  const fallback = normal.find(r=>r.path === fallbackRealm);
  if (fallback) {
    lines.push("", "## Intl fallback symbol identity", "",
      "[ECMA-402](https://tc39.es/ecma402/#sec-intl-object) gives each realm its own fallback symbol. " +
      "Lean proves distinct identities when legacy chaining is enabled. Node.js 25.2.1 vm contexts share the symbol " +
      "even though their constructors differ. The final assertion in the [original Script](" + link + fallback.path +
      ") fails in " + fallback.modes.join(" and ") + " mode. A separate run verifies both receivers and the symbol returned from the other realm.");
  }
  const repeated = normal.find(r=>r.path === repeatedMonth);
  if (repeated) {
    lines.push("", "## Repeated month designator", "",
      "The [duration grammar](https://tc39.es/proposal-temporal/#prod-DurationDate) permits at most one month field. " +
      "Lean proves a RangeError for `P1M2M`. Node.js 26.15.1 returns `P2M` instead. " +
      "The [original Script](" + link + repeated.path + ") fails in " + repeated.modes.join(" and ") + " mode. " +
      "A separate realm checks all 41 prior RangeErrors and the two-month result.");
  }
  const zones = normal.filter(r=>zoneConflict(r.path));
  if (zones.length) {
    lines.push("", "## Temporal time-zone components", "",
      "The [Temporal grammar](https://tc39.es/proposal-temporal/#prod-TimeZoneIANANameComponent) requires a leading letter, period or underscore in every component. " +
      "The final component of `[Bad/IANA/00]` starts with a digit. Lean proves a RangeError even when the operation ignores the annotation. " +
      "Node.js 26.15.1 returns normally for that input. The original Test262 assertion fails in each Script mode. " +
      "A separate realm checks the returned value and all remaining iterations.", "",
      "| Upstream source | Modes |", "| --- | --- |");
    for (const r of zones) lines.push("| [" + r.path.split("/").slice(3,-1).join(".") + "](" +
      link + r.path + ") | " + r.modes.join(", ") + " |");
  }
  const times = normal.filter(r => timeConflict(r.path));
  if (times.length) {
    lines.push("", "## Plain time disambiguation", "",
      "The complete string must be a valid month-day or year-month to require a time designator. " +
      "In both modes Node.js 26.15.1 throws a RangeError on `120000`. " +
      "A fresh realm checks the prefix of the trace and also isolates `1200` and `2020-0101`.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of times) {
      lines.push("| [" + r.path.slice("test/built-ins/Temporal/".length,-3) + "](" + link + r.path +
        ") | " + r.modes.join(", ") + " | All helper inputs checked | RangeError |");
    }
  }
  const derivedErrors = normal.filter(r => derivedConflict(r.path));
  if (derivedErrors.length) {
    lines.push("", "## Derived class without an initialized receiver", "",
      "The model restores the caller before GetThisBinding raises ReferenceError. " +
      "The observed exception instead uses the constructor realm’s ReferenceError prototype. " +
      "The original assertion compares the actual constructors, which have the same name.", "",
      ...derivedErrors.map(r => "- ["+r.path.split("/").at(-1)+"]("+link+r.path+")"));
  }
  const fieldOrder = normal.filter(r => isoConflict(r.path));
  if (fieldOrder.length) {
    lines.push("", "## Required ISO fields and range failures", "",
      "The model checks required fields before regulating dates and times. With no month and " +
      "year 1000000000, Node.js 26.15.1 raises RangeError where the Script expects TypeError. " +
      "Separate observations find the same reversal for missing day and hour 25 in both " +
      "date-time families. Each original Script stops at its third assertion.", "",
      ...fieldOrder.map(r => "- ["+r.path.split("/")[3]+"]("+link+r.path+")"));
  }
  const emptyEras = normal.filter(r => emptyEraConflict(r.path));
  if (emptyEras.length) {
    lines.push("", "## Empty era without an era year", "",
      "Lean treats an empty string as a supplied era. With no era year the pair is incomplete, " +
      "and the model derives TypeError. Node.js 26.15.1 returns a Buddhist calendar object on " +
      "the first conversion. The original Script fails its first assertion. A second realm " +
      "checks the fields, prototype and date of that returned object.", "",
      ...emptyEras.map(r => "- ["+r.path.split("/")[3]+"]("+link+r.path+")"));
  }
  const calendarFallback = normal.filter(r => fallbackConflict(r.path));
  if (calendarFallback.length) {
    lines.push("", "## Temporal calendar annotations", "",
      "The Era and MonthCode table omits `islamic`. Lean derives RangeError for the property bag " +
      "and for the date string under that calendar table. In Node.js 26.15.1 the property bag throws, " +
      "then the annotated date produces an object with calendarId `islamic-civil`. " +
      "The two diagnostics are identical. A second realm verifies which call failed the assertion.", "",
      ...calendarFallback.map(r => "- ["+r.path.split("/")[3]+"]("+link+r.path+")"));
  }
  const wide = normal.filter(r => r.path === wideDuration);
  if (wide.length) {
    assert.equal(wide.length,1);
    lines.push("", "## Temporal.Duration.from with a large day count", "",
      "Lean checks all 48 rows of [this Script](" + link + wideDuration + "). " +
      "The day count in `P18446744073709551615D` exceeds the duration range. " +
      "Node.js 26.15.1 returns a Duration, so the original RangeError assertion fails in both modes. " +
      "A second realm checks that return value and a smaller out-of-range input.");
  }
  const steps = normal.filter(r => r.path === concatStepPath);
  if (steps.length) {
    assert.equal(steps.length,1);
    lines.push("", "## Iterator.concat and abrupt steps", "",
      "In both modes of [this Script](" + link + concatStepPath + "), " +
      "[IteratorStepValue](https://tc39.es/ecma262/2026/multipage/control-abstraction-objects.html#sec-iterator.concat) " +
      "propagates a failure before Yield. Lean proves zero calls to the underlying return method. " +
      "Node.js 26.15.1 calls it once and fails the first counter assertion. " +
      "Independent probes also check a throwing done or value getter and a non-object step result.");
  }
  const reentry = normal.filter(r => reentryPaths.includes(r.path));
  if (reentry.length) {
    lines.push("", "## Iterator reentry during close", "",
      "The first `next()` yields a value. The outer `return()` then closes the underlying or inner iterator. " +
      "Its close callback calls the same helper while it is still executing. " +
      "The harness reports `" + reentryMessage + "`.", "",
      "| Upstream source | Modes | Expected and proved | Node.js 25.2.1 | Node.js 26.15.1 |",
      "| --- | --- | --- | --- | --- |");
    for (const r of reentry) {
      lines.push("| [`" + r.path.split("/").slice(-2).join("/") + "`](" + link + r.path +
        ") | " + r.modes.join(", ") + " | TypeError | Normal completion | TypeError |");
    }
  }
  const uninitialized = normal.filter(r => r.path === uninitializedDelete);
  if (uninitialized.length) {
    lines.push("", "## Computed super properties before initialization", "",
      "GetThisBinding throws before the computed key can call the base constructor. " +
      "Both Script modes on the pinned engine instead reach the constructor's Test262Error. " +
      "The harness reports `" + deleteMessage + "`.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of uninitialized) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | " + r.modes.join(", ") + " | ReferenceError | Test262Error |");
    }
  }
  const deleted = normal.filter(r => r.path === bindingPath || r.path === typedPath);
  if (deleted.length) {
    lines.push("", "## A binding removed by its own initializer or right operand", "",
      "The reference selects the object environment before the property disappears. " +
      "The two pinned runtimes run the original source in a fresh realm. " +
      "Separate controls check the target property, the global binding and the callback exception.", "",
      "| Upstream source | Mode | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of deleted) {
      const result = r.path === bindingPath
        ? "Object property is `true`, global is `undefined` | Property absent, global is `true`"
        : "Strict callback throws ReferenceError | Strict callback throws TypeError";
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | " + r.modes.join(", ") + " | " + result + " |");
    }
  }
  const environments = normal.filter(r => environmentChange(r.path));
  if (environments.length) {
    lines.push("", "## Assignment references across changes to scope", "",
      "A getter or right operand changes the scope after the reference has captured its environment. " +
      "The table gives the values at the first failing guard for each Script.", "",
      "| Upstream source | Read | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of environments) {
      const { access,expected,actual } = environmentChange(r.path);
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | `" + access +
        "` | `" + expected + "` | `" + actual + "` |");
    }
  }
  const keys = normal.filter(r => keyProfile(r.path));
  if (keys.length) {
    lines.push("", "## Computed property keys", "",
      "Lean retains the key produced by GetValue. The engine asks the key object for its string twice. " +
        "The assignment cases store the expected value but report two conversions. " +
        "The update cases throw inside the second conversion before any write.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of keys) {
      const name = r.path.split("/").slice(-2).join("/");
      const reason = keyProfile(r.path) === "updateAccess" ? "Second call throws" : "Counter is 2";
      lines.push("| [`" + name + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | One conversion | " + reason + " |");
    }
  }
  const properties = normal.filter(r => changedProperty(r.path));
  if (properties.length) {
    lines.push("", "## Unicode property escapes", "",
      "The model uses Unicode 17.0. The pinned engine uses Unicode 16.0. " +
        "New scripts fail during parsing. Changed sets fail on the first affected symbol in harness order.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of properties) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | Normal completion | " + propertyObservation(r.path) + " |");
    }
  }
  const published = normal.filter(r => publicationPath(r.path));
  if (published.length) {
    lines.push("", "## Global declarations before eval failure", "",
      "The [ES2025 declaration checks](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-evaldeclarationinstantiation) " +
      "reject the function named `NaN` before installing any new binding. In Node.js 25.2.1 " +
      "the preceding declaration leaves a writable, enumerable and configurable own property. " +
      "The primary observation uses the original Script and unmodified harness.", "",
      "| Upstream source | Modes | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of published) {
      const name = r.path.split("/").slice(-2).join("/");
      lines.push("| [`" + name + "`](" + link + r.path + ") | " + r.modes.join(", ") +
        " | No new binding | Own property `" + publishedKey(r.path) + "` |");
    }
  }
  if (normal.some(r => r.path === evalSpreadPath)) {
    lines.push("", "## Direct eval with a final spread", "",
      "The [call algorithm](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-function-calls-runtime-semantics-evaluation) " +
      "evaluates the argument list before passing its first string to direct eval. In " +
      "[`eval-spread.js`](" + link + evalSpreadPath + ") the [Lean proof](../../lean/Test262EvalArguments.lean) " +
      "updates the local binding to 1 and preserves the outer string. " +
      "In both modes Node.js 25.2.1 leaves the local string intact and updates the global binding to 1. " +
      "Both evaluations advance the iterator three times. The observer pins the failing assertion, " +
      "the exception identity, both bindings and the final iterator counter.");
  }
  if (normal.some(r => r.path === annexNestedPath)) {
    lines.push("", "## Nested block functions", "",
      "In [the nested block](" + link + annexNestedPath + ") the outer declaration supplies the function returning 1. " +
      "Replacing the inner declaration with a var conflicts with the outer lexical name. " +
      "Node.js 25.2.1 instead exposes the inner function returning 2, so the original SameValue assertion fails.");
  }
  const providers = normal.filter(r => exportedResource(r.path));
  if (providers.length) {
    lines.push("", "## Exported resource bindings", "",
      "The [binding initializer](https://tc39.es/ecma262/multipage/ecmascript-language-statements-and-declarations.html#sec-let-and-const-declarations-runtime-semantics-evaluation) " +
      "registers a resource with the module environment. The module must " +
      "[dispose it](https://tc39.es/ecma262/multipage/ecmascript-language-scripts-and-modules.html#sec-source-text-module-record-execute-module) " +
      "before the importing module reads the live flag. Lean checks the local binding, " +
      "the call and its asynchronous continuations, and the subsequent read. " +
      "On Node.js 25.2.1 and 26.15.1 the provider finishes with the exported flag still false. " +
      "The client assertion throws Test262Error before the completion callback.", "",
      "| Upstream source | Proved flag | Both runtimes |", "| --- | --- | --- |");
    for (const r of providers) lines.push("| [" + r.path.split("/").at(-1) +
      "](" + link + r.path + ") | true | false |");
  }
  const immutableWrites = normal.filter(r => typedImmutableUint8Profile(r.path));
  if (immutableWrites.length) {
    lines.push("", "## Decoding into an immutable buffer", "",
      "Under the [immutable ArrayBuffer proposal](https://tc39.es/proposal-immutable-arraybuffer/#sec-validateuint8array), " +
      "validation for a write throws TypeError before decoding or reading options. " +
      "Node.js 26.15.1 with `--js-immutable-arraybuffer` returns normally from the first decoder call. " +
      "The original assertion then throws Test262Error in both modes. A separate realm checks the return value, " +
      "the bytes and the order of option reads. In a control on the same immutable view, `fill` throws TypeError.", "",
      "| Upstream script | Expected bytes | Observed bytes |", "| --- | --- | --- |");
    for (const r of immutableWrites) lines.push("| [" + r.path.split("/").at(-2) + "](" + link + r.path +
      ") | 1, 2, 3, 4 | 102, 111, 111, 4 |");
  }
  if (normal.some(r => uint8LimitDifference(r.path))) {
    lines.push("", "## Base64 decoding into a full array", "",
      "The [trailing input script](" + link + uint8LimitPaths[0] +
      ") decodes `aaaa#` into three bytes. [FromBase64](https://tc39.es/ecma262/multipage/indexed-collections.html#sec-frombase64) " +
      "stops once the first quartet fills the destination. Lean proves that every suffix is ignored at this capacity. " +
      "In both modes Node.js 25.2.1 writes the three bytes and throws SyntaxError in the first full-buffer case. " +
      "A second realm checks the completed prefix, the options and the bytes after the exception. " +
      "This file earns no matched coverage.");
  }
  if (normal.some(r => r.path === emptySharedPath)) {
    lines.push("", "## Slicing an empty SharedArrayBuffer", "",
      "Lean proves that [the empty shared buffer script](" + link + emptySharedPath +
      ") creates a fresh result. The specification allocates a [new shared data block](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-createsharedbytedatablock) even for zero bytes. " +
      "The [slice algorithm](https://tc39.es/ecma262/multipage/structured-data.html#sec-sharedarraybuffer.prototype.slice) checks block identity. " +
      "Node.js 25.2.1 throws TypeError on the first call in both modes. " +
      "An independent realm verifies the receiver, the empty argument list and the exact exception. This file earns no matched coverage.");
  }
  const stack = normal.filter(r => stackAccessProfile(r.path));
  if (stack.length) {
    lines.push("", "## Error stack accessors", "",
      stack.length + " scripts exercise the [Stage 3 draft](https://tc39.es/proposal-error-stack-accessor/) " +
      "which installs an accessor on Error.prototype. The pinned engine installs an own accessor on fresh " +
      "errors instead. Each observation checks the precise failure in both modes. These scripts are excluded from matched coverage.", "",
      "| Upstream script | First failure | Diagnostic |", "| --- | --- | --- |");
    for (const r of stack) {
      const [type,message] = stackAccessDiagnostic(stackAccessProfile(r.path));
      lines.push("| [" + r.path.split("/").at(-1) + "](" + link + r.path +
        ") | " + type + " | `" + message + "` |");
    }
  }
  if (normal.some(r => r.path === atomicLockFreePath)) {
    lines.push("", "## Fractional atomic sizes", "",
      "The [size conversion](https://tc39.es/ecma262/multipage/structured-data.html#sec-atomics.islockfree) " +
      "truncates a fraction before querying the agent. Lean proves all 14 comparisons in " +
      "[corner-cases.js](" + link + atomicLockFreePath + ") for every permitted choice of the agent fields. " +
      "In each Script mode Node.js 25.2.1 returns false for 2.1 and true for 2. " +
      "The twelfth assertion throws Test262Error. Separate probes also distinguish 2.9 from 2 " +
      "and 4.5 from 4. These probes earn no coverage.");
  }
  const captured = normal.filter(r => atomicCapturedProfile(r.path));
  if (captured.length) {
    lines.push("", "## Atomic wait and notify during index conversion", "",
      "[ValidateAtomicAccess](https://tc39.es/ecma262/multipage/structured-data.html#sec-validateatomicaccess) " +
      "captures the length before converting the index. After growth from zero, the original index is out of bounds. " +
      "Node.js 25.2.1 proceeds to a throwing count or value conversion. After detachment or a shrink to zero, " +
      "the original index was valid and notify on a non-shared buffer should return zero. Node.js throws RangeError.", "",
      "| Upstream source | Proved result | Node.js |", "| --- | --- | --- |");
    for (const r of captured) {
      const shrinks = atomicCapturedPaths(atomicCapturedProfile(r.path),"RangeError").includes(r.path);
      lines.push("| [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ") | " +
        (shrinks ? "0 | RangeError" : "RangeError before further conversion | Test262Error") + " |");
    }
  }
  const atomicRange = normal.filter(r => atomicRevalidateDifference(r.path));
  if (atomicRange.length) {
    lines.push("", "## Atomic access after shrinking an array buffer", "",
      "A conversion leaves seven bytes for a length-tracking Int32Array. The second element needs bytes four through seven. " +
      "The [current draft](https://tc39.es/ecma262/multipage/structured-data.html#sec-revalidateatomicaccess) " +
      "checks the last byte and requires RangeError. The [2026 edition](https://tc39.es/ecma262/2026/multipage/structured-data.html#sec-revalidateatomicaccess) " +
      "checks the starting byte. The proof follows the draft. In both modes Node.js 25.2.1 throws TypeError " +
      "on the first constructor and the original harness raises Test262Error.", "");
    for (const r of atomicRange) {
      lines.push("- [Atomics." + r.path.split("/").at(-2) + "](" + link + r.path + ")");
    }
  }
  const smTypedFixed = normal.filter(r => smTypedIntegrityProfile(r.path));
  if (smTypedFixed.length) {
    lines.push("", "## Integrity of live and detached fixed typed arrays", "",
      "Preventing extensions precedes the first indexed descriptor change. On a live nonempty view, sealing or freezing throws and leaves the view nonextensible. The configurable index keeps both integrity checks false. A detached view without extra keys passes both checks after prevention. The pinned engine reports a different result for each Script. Fresh realms check the original assertion and all nine transitions.", "");
    for (const r of smTypedFixed)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const smTypedSeal = normal.filter(r => smTypedSealProfile(r.path));
  if (smTypedSeal.length) {
    lines.push("", "## Strict writes after sealing an indexed view", "",
      "This case adds ordinary properties to the view. The first indexed descriptor prevents sealing a live nonempty view. Separate observations verify the precise failed assertion and the effect of strict writes on existing and new properties.", "");
    for (const r of smTypedSeal)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const negativeIndex = normal.filter(r => withResizeDifference(r.path));
  if (negativeIndex.length) {
    lines.push("", "## TypedArray.with and a changing length", "",
      "[ECMA-262](https://tc39.es/ecma262/multipage/indexed-collections.html#sec-%typedarray%.prototype.with) " +
      "computes the absolute index from the initial length. After value conversion it validates this index against the new length. " +
      "[Node.js 25.2.1](https://github.com/nodejs/node/blob/v25.2.1/deps/v8/src/builtins/typed-array-with.tq#L18-L45) " +
      "uses the new length for both steps. In each mode the original assertion fails on the first constructor. " +
      "A separate realm captures its result or exception.", "",
      "| Upstream source | Modes | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of negativeIndex) {
      const observed = r.path.includes("/BigInt/") ? "BigInt64Array throws TypeError" :
        r.path.includes("-in-bounds.js") ? "Float64Array returns an empty array" : "Float64Array returns [123, NaN, NaN, NaN]";
      lines.push("| [" + r.path.split("/with/").at(-1) + "](" + link + r.path +
        ") | sloppy and strict | RangeError | " + observed + " |");
    }
  }
  const regions = normal.filter(r => regionPath(r.path));
  if (regions.length) {
    lines.push("", "## TypedArray subarray constructor arguments", "",
      "For an omitted end and a length-tracking view, " +
      "[ECMA-262](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-%typedarray%.prototype.subarray) " +
      "passes two arguments to the species constructor. The [Lean derivation](../../lean/Test262TypedSpeciesRegionArgs.lean) " +
      "also checks the fixed-length case. Node.js 25.2.1 supplies an extra undefined for the length-tracking case. " +
      "A custom constructor can observe the difference through its arguments object.", "",
      "| Upstream source | Modes | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of regions) {
      lines.push("| [`" + r.path.split("/subarray/").at(-1) + "`](" + link + r.path +
        ") | sloppy and strict | `[buffer, offset]` | `[buffer, offset, undefined]` |");
    }
  }
  const positions = normal.filter(r => tailPositionPath(r.path));
  if (positions.length) {
    lines.push("", "## Strict return expressions and statements", "",
      "The [Lean trace](../../lean/Test262TailPositionTrace.lean) shows how each recursive transfer " +
      "replaces the current frame. With the pinned bound of 100,000 the base case increments " +
      "the counter once. Node.js throws its own RangeError before that write, with the counter " +
      "still zero and no final assertion observed.", "",
      "| Upstream source | Mode | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of positions) {
      lines.push("| [" + r.path.slice("test/language/".length) + "](" + link + r.path +
        ") | " + r.modes[0] + " | `callCount` is 1 | `RangeError` with message `Maximum call stack size exceeded` |");
    }
  }
  const calls = normal.filter(r => callTailPath(r.path));
  if (calls.length) {
    lines.push("", "## Ordinary tail calls", "",
      "The [Lean proof](../../lean/Test262CallTail.lean) binds the original Script and the pinned " +
      "100,000-step helper. The recursive function is strict in both Script modes. A local or " +
      "global alias named `eval` calls the same ordinary function. A `with` binding also supplies " +
      "the receiver. Only the base case increments `callCount`. The Node.js process reaches its " +
      "stack limit with `callCount` still zero, before the assertion runs.", "",
      "| Upstream source | Mode | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of calls) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | " + r.modes[0] + " | `callCount` is 1 | `RangeError` with message `Maximum call stack size exceeded` |");
    }
  }
  const tails = normal.filter(r => tailPath(r.path));
  if (tails.length) {
    lines.push("", "## Strict tail calls in tagged templates", "",
      "The [Lean derivation](../../lean/Test262TemplateTail.lean) checks the original strict Script and " +
      "the pinned helper. The recursive tagged call transfers control in tail position. The local variable " +
      "captured by the enclosing function is updated at zero. On Node.js 25.2.1 the stack limit is reached " +
      "before completion with the helper's 100,000 steps.", "",
      "| Upstream source | Mode | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of tails) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path +
        ") | strict | `true` | `RangeError` with message `Maximum call stack size exceeded` |");
    }
  }
  const sum = normal.filter(r => sumPath(r.path) || mathSumProfile(r.path));
  if (sum.length) {
    lines.push("", "## Math.sumPrecise", "",
      "The [ES2026 method](https://tc39.es/ecma262/2026/multipage/numbers-and-dates.html#sec-math.sumprecise) " +
      "is absent in Node.js 25.2.1. A second realm traces the helper calls or the missing method read.", "",
      "| Upstream source | Modes | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of sum) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | Normal completion | " + (sumPath(r.path) ? sumObservation(r.path) : mathSumObservation(r.path)) + " |");
    }
  }
  const variants = normal.filter(r => variantPath(r.path));
  if (variants.length) {
    lines.push("", "## Locale variants", "",
      "The [ECMA-402 accessor](https://tc39.es/ecma402/2026/#sec-Intl.Locale.prototype.variants) is missing in Node.js 25.2.1. " +
      "Lean checks its descriptor, getter metadata and receiver guard. A separate trace confirms the missing lookup. " +
      "The branding test catches eight TypeErrors, each raised before the getter could run.", "",
      "| Upstream source | Modes | Expected and proved | Node.js observation |", "| --- | --- | --- | --- |");
    for (const r of variants) {
      const comparison = r.path === variantBrandPath
        ? "Eight rejected receivers | Eight failures reading `get` of undefined"
        : "Normal completion | TypeError reading `" + variantField(r.path) + "` of undefined";
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | " + comparison + " |");
    }
  }
  const hourCycleRegions = normal.filter(r => regionInfoDifference(r.path));
  if (hourCycleRegions.length) {
    lines.push("", "## Subdivision region and hour cycles", "",
      "The two Scripts request the English hour cycle for the subdivision gbeng. " +
      "The observed h12 differs from the h23 of the corresponding en-GB reference.", "",
      "| Upstream source | Modes | First Node.js assertion failure |",
      "| --- | --- | --- |");
    for (const r of hourCycleRegions) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | " + intlRegionMessage(r.path) + " |");
    }
  }
  const serviceGaps = normal.filter(r => serviceDifference(r.path));
  if (serviceGaps.length) {
    lines.push("", "## Advertised and usable identifiers", "",
      "The conditional proofs require agreement between each service and its advertised catalog. " +
      "The kernel also proves how a missing currency or an exhausted locale search violates that condition.", "");
    for (const r of serviceGaps) {
      const detail = r.profile === "intlCatalogDisplay"
        ? "All 162 listed currencies have names. The 94th uppercase code, ADP, has an English display name but is absent from the list."
        : "The seventh advertised collation, pinyin, is selected by none of the ten tested locales.";
      lines.push("- [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") " + detail +
        " Both Script modes stop at `" + serviceMessage(r.path) + "`.");
    }
  }
  const nonContinental = normal.filter(r => catalogZoneDifference(r.path));
  for (const r of nonContinental) {
    lines.push("", "## Non-continental time zone identifiers", "",
      "The [upstream time zone check](" + link + r.path + ") expects 26 fixed-offset names and UTC. " +
      "The runtime omits all 27 from the advertised list of 418 identifiers. " +
      "The first failing assertion in both modes reports `" + catalogZoneMessage(r.path) + "`.");
  }
  for (const r of normal.filter(r => intlTagAliasProfile(r.path) === "intlTagAliasYes")) {
    lines.push("", "## Unicode extension aliases in Intl.getCanonicalLocales", "",
      "Lean checks all ten calls in [this Script](" + link + r.path + "). " +
      "After five matching replacements, the sixth call shortens `und-u-ka-yes` to `und-u-ka` in Node.js. " +
      "The CLDR 48 alias table leaves the `ka` keyword unchanged. Both modes repeat the exact failure " +
      "in fresh realms before and after instrumentation.", "", "`" + intlTagAliasDifferenceMessage + "`");
  }
  for (const r of normal.filter(r => intlDurationMixedSite(r.path))) {
    lines.push("", "## Mixed duration fields near the limit", "",
      "The [mixed-unit test](" + link + r.path + ") reaches an exact total 24,576,000 nanoseconds " +
      "below the limit. Lean verifies all three assertions. Node.js 25.2.1 passes the first two " +
      "and throws RangeError at the format call before the third assertion. Both modes repeat the failure " +
      "in fresh realms and check the reads of the duration record.");
  }
  const pluralBigInts = normal.filter(r => intlPluralBigIntDifferenceSite(r.path));
  if (pluralBigInts.length) {
    lines.push("", "## PluralRules BigInt arguments", "",
      "The 2026 edition converts BigInts to exact mathematical values. The 2025 edition uses ToNumber and throws TypeError. " +
      "Node.js 25.2.1 follows the earlier conversion at the first BigInt argument in each Script mode.", "");
    for (const r of pluralBigInts)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const intlPluralDecimalDifference = normal.filter(r => intlPluralDecimalDifferenceSite(r.path));
  if (intlPluralDecimalDifference.length) {
    lines.push("", "## PluralRules and exact decimal strings", "",
      "With `ceil` and zero fraction digits, the string `1.0000000000000001` rounds to 2 in the 2026 edition. Its Number literal rounds to 1 before plural selection. Node.js 25.2.1 returns `one` for both inputs, following the earlier conversion. The second comparison fails in both Script modes.", "");
    for (const r of intlPluralDecimalDifference)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const intlLocaleDirectionDifference = normal.filter(r => intlLocaleDirectionDifferenceSite(r.path));
  if (intlLocaleDirectionDifference.length) {
    lines.push("", "## Unknown text direction", "",
      "Under the stated CLDR 48 script metadata, ECMA-402 creates an own direction property with value undefined when direction cannot be determined. The pinned engine returns ltr. The separate observer checks the exact first failing comparison and all earlier assertions.", "");
    for (const r of intlLocaleDirectionDifference)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const intlLocaleNumeralsDifference = normal.filter(r => intlLocaleNumeralsDifferenceSite(r.path));
  if (intlLocaleNumeralsDifference.length) {
    lines.push("", "## Numbering systems in use", "",
      "The [pinned test](https://github.com/tc39/test262/commit/44cb9212bee64bec2775f53af2c988662818eb66) targets [a draft](https://github.com/tc39/ecma402/pull/1074) that includes additional numbering systems used in a region. Under the modeled data the pinned engine agrees with [ECMA-402 (2026)](https://tc39.es/ecma402/2026/#sec-numberingsystemsoflocale), which returns the first system. Its third assertion therefore fails on Arabic after two successes.", "");
    for (const r of intlLocaleNumeralsDifference)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const intlLocaleLookupResolve = normal.filter(r => intlLocaleLookupResolveSite(r.path));
  if (intlLocaleLookupResolve.length) {
    lines.push("", "## Chinese collation resolution", "",
      "The locale API returns pinyin for zh. When the same collation is requested in the constructor, Node.js 25.2.1 reports default in resolvedOptions(). Both modes check the preceding comparisons and the precise exception in fresh realms.", "");
    for (const r of intlLocaleLookupResolve)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  const intlCaseList = normal.filter(r => intlCaseListSite(r.path));
  if (intlCaseList.length) {
    lines.push("", "## Case conversion and invalid locale lists", "",
      "TransformCase first canonicalizes the complete locale list. The second tag is invalid, so Lean proves a RangeError. Node.js returns the empty string in both cases and the unmodified Test262 assertion fails. A separate realm checks the returned value and confirms that Intl.getCanonicalLocales rejects the same list.", "");
    for (const r of intlCaseList)
      lines.push("- [" + r.path.split("/").slice(-2).join("/") + "](" + link + r.path + ")");
  }
  for (const r of normal.filter(r => r.path === "test/intl402/DateTimeFormat/timezone-legacy-non-iana.js")) {
    lines.push("", "## Legacy time zone names", "",
      "The [legacy name test](" + link + r.path + ") expects 25 invalid identifiers. " +
      "In both modes Node.js 25.2.1 accepts the first, ACT, and resolves it to Australia/Darwin. " +
      "Both the untouched and observed runs must reach that exact assertion failure.");
  }
  for (const r of normal.filter(r => intlDurationSplitSite(r.path))) {
    lines.push("", "## Split duration fields at the last valid nanosecond", "",
      "The [split-field test](" + link + r.path + ") checks both signs and 21 ways of decomposing the limit. " +
      "Lean checks all 84 format calls. Node.js 25.2.1 completes 91 assertions and raises RangeError on " +
      "call 73, at the first positive millisecond and microsecond split just inside the limit.");
  }
  for (const r of normal.filter(r => intlDurationPrecisionSite(r.path))) {
    lines.push("", "## Precision of fractional seconds", "",
      "The [digital duration test](" + link + r.path + ") checks three combinations with exact mathematical " +
      "values, assuming consistent lower-level number and list formatting, a colon separator and exact 10 to the ninth power. " +
      "At 10,000,000 seconds plus one nanosecond, the helper yields `0:00:10000000.000000001`. " +
      "Node.js 25.2.1 returns `0:00:10000000.000000002` and fails the first assertion in each mode.");
  }
  for (const r of normal.filter(r => intlDurationSeparatorSite(r.path))) {
    lines.push("", "## Digital time after a day with no displayed hours", "",
      "In the [hoursDisplay test](" + link + r.path + "), the first two times agree. " +
      "When the duration includes a day, the English short unit list joins the day and the clock as " +
      "`1 day, 01:02`. Node.js 25.2.1 produces `1 day:01:02` and raises Test262Error on the third comparison in each mode.");
  }
  for (const r of normal.filter(r => intlDateOffsetDifferenceSite(r.path))) {
    lines.push("", "## Unicode minus in time zone offsets", "",
      "The [offset test](" + link + r.path + ") requires RangeError for U+2212 in all three inputs. " +
      "Node.js 25.2.1 accepts the first input and the untouched Script stops at the first assertion in both modes. " +
      "A separate probe compares all three inputs with ASCII offsets and checks the zero forms independently.", "",
      "The observed assertion is `" + intlDateOffsetDifferenceMessage + "`.");
  }
  for (const r of normal.filter(r => unicodeAliasDifference(r.path))) {
    lines.push("", "## Unicode locale key aliases", "",
      "The [upstream generator](" + link + r.path + ") visits all 936 keys in the Lean proof. " +
      "The CLDR 48 alias table shortens `yes` to an implicit `true` for five keys. " +
      "The first key `aa` falls outside that set. Node.js 25.2.1 drops `yes` and closes the generator " +
      "on the first assertion in both modes.", "",
      "The observer checks the generator identity and the error after closing. Its message is `" + aliasMessage + "`.");
  }
  const keywordGaps = normal.filter(r => intlKeywordDifferenceSite(r.path));
  if (keywordGaps.length) {
    lines.push("", "## Intl.Locale keyword values", "",
      "Lean verifies the complete Scripts. Node.js 25.2.1 preserves the uppercase input `UNKNOWN` " +
      "for three options and returns the string `true` for two empty extension values. " +
      "The observer repeats each failure in a fresh realm and checks the earlier successful calls.", "",
      "| Upstream source | Modes | First Node.js assertion failure |",
      "| --- | --- | --- |");
    for (const r of keywordGaps) {
      lines.push("| [`" + r.path.split("/").slice(-2).join("/") + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | " + intlKeywordDifferenceMessage(r.path) + " |");
    }
  }
  const firstDays = normal.filter(r => firstDayDifference(r.path));
  if (firstDays.length) {
    lines.push("", "## First day of the week in Intl.Locale", "",
      "The certificates check the full table of options and Unicode extension values. " +
      "Each observation also isolates the first failing comparison in a fresh realm.", "",
      "| Upstream source | Modes | First Node.js assertion failure |",
      "| --- | --- | --- |");
    for (const r of firstDays) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | " + firstDayMessage(r.path) + " |");
    }
  }
  const bufferAssertions = normal.filter(r => regExpBufferDifferences.includes(r.path));
  if (bufferAssertions.length) {
    lines.push("", "## RegExp buffer boundary assertions", "",
      "Lean checks the [Stage 3 grammar and matching rules](https://github.com/tc39/proposal-regexp-buffer-boundaries/blob/23279d1d82df38972fe5fba6029910486b194591/spec/index.html). " +
      "Both Node.js 25.2.1 and 26.15.1 reject the first literal at parse time. " +
      "The two quantifier tests throw SyntaxError under both grammars and count separately in proof coverage.", "",
      "| Upstream source | Modes | First parse error on both runtimes |",
      "| --- | --- | --- |");
    for (const r of bufferAssertions) {
      const name = r.path.split("/buffer-boundaries/")[1];
      lines.push("| [" + name + "](" + link + r.path + ") | " + r.modes.join(", ") +
        " | `" + regExpBufferMessage(r.path) + "` |");
    }
  }
  const legacyRegexps = normal.filter(r => legacyRegExpDifferences.includes(r.path));
  if (legacyRegexps.length) {
    lines.push("", "## Legacy RegExp proposal", "",
      "Lean checks the [pinned proposal](https://github.com/tc39/proposal-regexp-legacy-features/blob/" +
      regExpLegacyAccessRevision + "/README.md) for these legacy APIs. " +
      "Node.js 25.2.1 and 26.15.1 both stop at the same assertion in each Script mode. " +
      "The table records the first failure. Separate probes continue across all keys and receiver forms.", "",
      "| Upstream source | Modes | Proposal | Both Node.js runtimes |",
      "| --- | --- | --- | --- |");
    for (const r of legacyRegexps) {
      const descriptor = r.path.endsWith("/prop-desc.js");
      const compile = r.path.includes("/compile/");
      const name = r.path.split("/").slice(-2).join("/");
      lines.push("| [" + name + "](" + link + r.path + ") | " + r.modes.join(", ") +
        " | " + (descriptor ? "No setter" : "TypeError from the calling realm") +
        " | " + (descriptor ? "Setter is present" : compile ? "Returns the receiver" : "Getter returns a string") + " |");
    }
  }
  const folded = normal.filter(r => regExpSetFoldPath(r.path));
  if (folded.length) {
    lines.push("", "## Case folding with Unicode sets", "",
      "Lean checks all assertions using simple case folding before set operations. " +
        "Node.js 25.2.1 fails the first assertion in each of these Scripts.", "",
      "| Upstream source | Modes | Expected and proved | First Node.js assertion failure |",
      "| --- | --- | --- | --- |");
    for (const r of folded) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | Normal completion | " + regExpSetFoldMessage(r.path) + " |");
    }
  }
  const decorators = normal.filter(r => decoratorProfile(r.path));
  if (decorators.length) {
    lines.push("", "## Decorators and automatic accessors", "",
      "The [draft semantics](../../test262/README.md#decorator-proposal) admit the following programs. " +
      "The pinned parser rejects them before evaluation. The observer checks the first offending token, " +
      "source line and position in each mode.", "",
      "| Upstream source | Modes | Draft behavior | Rejected token |", "| --- | --- | --- | --- |");
    const claims = {
      decoratorGroup: "Class definition and ordered decorator calls",
      decoratorElement: "Method or field decoration",
      decoratorPrivate: "Private name lookup and nested class",
      decoratorAccessor: "Prototype getter and setter",
    };
    for (const r of decorators) {
      const profile = decoratorProfile(r.path);
      assert.ok(Object.hasOwn(claims,profile),r.path);
      const token = profile === "decoratorAccessor" ? "$" : "@";
      lines.push("| [`" + r.path.slice(14) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | " + claims[profile] + " | `" + token + "` |");
    }
  }
  const unicode = normal.filter(r => unicodeGap.includes(r.path));
  if (unicode.length) {
    lines.push("", "## Unicode versions", "",
      "Lean checks identifiers against Unicode 17.0. The pinned engine uses Unicode 16.0. " +
        "Each source contains at least one new ID_Start or ID_Continue code point. " +
        "Node.js rejects both Script modes before execution.", "",
      "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
    for (const r of unicode) {
      lines.push("| [`" + r.path.split("/").at(-1) + "`](" + link + r.path + ") | " +
        r.modes.join(", ") + " | Normal completion | SyntaxError during parsing |");
    }
  }
  lines.push("", "## Class fields", "",
    "Test262 expects an escaped field name followed by another class element. " +
      "Lean proves normal completion. Node.js rejects the source during parsing.", "",
    "| Upstream source | Modes | Expected and proved | Node.js |", "| --- | --- | --- | --- |");
  for (const r of normal) {
    if (stackAccessProfile(r.path) || typedImmutableUint8Profile(r.path) || uint8LimitDifference(r.path) || r.path === emptySharedPath || r.path === atomicLockFreePath || r.path === annexNestedPath || exportedResource(r.path) || atomicCapturedProfile(r.path) || atomicRevalidateDifference(r.path) || smTypedIntegrityProfile(r.path) || smTypedSealProfile(r.path) || withResizeDifference(r.path) || deferredCallPath(r.path) || r.path === bindingPath || r.path === typedPath ||
        r.path === shadowOrdinaryPath || r.path === shadowExportPath || r.path === usingConstantDifference || r.path === disposeDifference || derivedConflict(r.path) || isoConflict(r.path) || emptyEraConflict(r.path) || fallbackConflict(r.path) || r.path === wideDuration || r.path === superOrderPath || r.path === superSequencePath || classLabelDifferences.includes(r.path) || globalBridgeDifferencePaths.includes(r.path) || timeConflict(r.path) || r.path === fallbackRealm || r.path === repeatedMonth || zoneConflict(r.path) || r.path === concatStepPath || r.path === uninitializedDelete || allDatePaths.includes(r.path) || reentryPaths.includes(r.path) || evalPaths.has(r.path) ||
        regExpBufferDifferences.includes(r.path) || legacyRegExpDifferences.includes(r.path) || r.path === concatLimit || environmentChange(r.path) || keyProfile(r.path) || changedProperty(r.path) ||
        publicationPath(r.path) || tailPositionPath(r.path) || callTailPath(r.path) || tailPath(r.path) || r.path === evalSpreadPath || regionPath(r.path) || sumPath(r.path) || mathSumProfile(r.path) || regionInfoDifference(r.path) || serviceDifference(r.path) || catalogZoneDifference(r.path) || intlDurationMixedSite(r.path) || intlPluralBigIntDifferenceSite(r.path) || intlPluralDecimalDifferenceSite(r.path) || intlLocaleDirectionDifferenceSite(r.path) || intlLocaleNumeralsDifferenceSite(r.path) || intlLocaleLookupResolveSite(r.path) || intlCaseListSite(r.path) || r.path === "test/intl402/DateTimeFormat/timezone-legacy-non-iana.js" || intlDurationSplitSite(r.path) || intlDurationPrecisionSite(r.path) || intlDurationSeparatorSite(r.path) || intlDateOffsetDifferenceSite(r.path) || intlKeywordDifferenceSite(r.path) || intlTagAliasProfile(r.path) === "intlTagAliasYes" || unicodeAliasDifference(r.path) || firstDayDifference(r.path) || variantPath(r.path) || regExpSetFoldPath(r.path) || decoratorProfile(r.path) || unicodeGap.includes(r.path) || r.modes.includes("module") || throwTypeDiagnostics.has(r.path) ||
        proxyWithDiagnostics.has(r.path)) continue;
    const name = r.path.split("/").slice(2).join("/");
    assert.match(name, /^(expressions|statements)\/class\/elements\/escaped-(get|set)-field-asi-before-[a-z-]+\.js$/);
    lines.push("| [`" + name + "`](" + link + r.path + ") | " + r.modes.join(", ") +
      " | Normal completion | SyntaxError during parsing |");
  }
  lines.push("", "## Parser", "",
    "The Lean proof expects a syntax error during parsing. Node.js accepts these Scripts. " +
      "The harness never executes them.", "",
    "| Upstream source | Syntax | Modes |", "| --- | --- | --- |");
  for (const r of parsed) {
    const base = "test/language/expressions/dynamic-import/syntax/invalid/";
    const call = "test/language/expressions/assignmenttargettype/";
    let name = r.path.split("/").at(-1), syntax;
    if (r.path.startsWith(base)) {
      syntax = r.features.includes("source-phase-imports") ? "Source-phase import" : "Dynamic import";
    } else if (r.path.startsWith(call)) {
      assert.deepEqual(r.modes, ["strict"]);
      syntax = "Call expression as assignment target";
    } else if (/^test\/language\/statements\/(await-)?using\/syntax\/escaped-(await|using)\.js$/.test(r.path)) {
      syntax = "Escaped resource keyword";
      name = r.path.split("/").slice(-3).join("/");
    } else {
      assert.match(r.path, /^test\/language\/statements\/for(-of)?\/head-using-escaped\.js$/);
      syntax = "Escaped using";
      name = r.path.split("/").slice(-2).join("/");
    }
    assert.match(name, /^[a-z0-9\/-]+\.js$/);
    lines.push("| [`" + name + "`](" + link + r.path + ") | " + syntax + " | " + r.modes.join(", ") + " |");
  }
  const unavailable = rows.filter(r => r.status === "pending" && r.reason === "No engine result");
  assert.equal(unavailable.length, summary.unobserved.files);
  assert.equal(unavailable.reduce((n,r) => n + r.modes.length, 0), summary.unobserved.variants);
  lines.push("", "## No engine result", "",
    "The engine returned no usable result for four syntax checks, an asynchronous module cycle and an iterator close. " +
      "The pinned engines also lack Iterator.prototype.join, Iterator.zip, Iterator.zipKeyed, Promise.allKeyed and Promise.allSettledKeyed. " +
      "Several Locale checks require the variants option or getter. " +
      "CI checks the Lean proof only. These entries do not count as engine disagreements.", "",
    "| Upstream source | Expected and proved | Modes |", "| --- | --- | --- |");
  for (const r of unavailable) {
    const cycle = r.path === cyclePath, closing = r.path === rejectedClosePath;
    const proposal = proposalProfile(r.path);
    const config = r.path === shadowConfigPath;
    assert.equal(r.phase, cycle || closing || config || kernelLocalePaths.includes(r.path) || proposal ? "positive" : "parse");
    const expected = cycle ? "Both imports reject with the same Error"
      : closing ? "The original mapper error survives the close rejection"
      : r.path === intlGetterOrderPath ? "The Locale constructor reads variants between region and calendar. Both pinned engines skip that getter."
      : r.path === intlVariantsPath ? "Invalid variants produce RangeError. [The pinned engines skip the variants option](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52649354523)."
      : r.path === intlLocalePath ? "Abrupt Locale option access including variants. [Both engines omit that read](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52649354523)."
      : kernelLocalePaths.includes(r.path) ? "Locale variants and getter results. The pinned engines lack the variants getter."
      : config ? "Deletion on an ordinary global with configurable extensions. [Node.js 25.2.1 aborted during enumeration](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52648915607)."
      : proposal ? "Normal completion with proposal semantics" : "SyntaxError";
    const label = proposal ? r.path.slice("test/built-ins/".length) : r.path.split("/").at(-1);
    lines.push("| [`" + label + "`](" + link + r.path + ") | " + expected + " | " +
      r.modes.join(", ") + " |");
  }
  if (summary.findings?.files) {
    const findings = rows.filter(r => {
      if (r.status !== "pending") return false;
      const group = diagnosticProfile(r.path);
      if (!group) return false;
      assert.equal(r.reason, diagnosticReason(group), r.path);
      return true;
    });
    assert.equal(findings.length, summary.findings.files);
    assert.equal(findings.reduce((n,r) => n + r.modes.length, 0), summary.findings.variants);
    lines.push("", "## Separate diagnostics", "",
      "These proofs explain behaviors outside the set of conformance claims. " +
      "They contribute to neither proof coverage nor the count of engine disagreements. " +
      "See [the assumptions and comparison procedure](../../test262/README.md#separate-diagnostics).", "",
      "| Upstream source | Reason | Observed in the declared modes |", "| --- | --- | --- |");
    for (const r of findings) {
      const group = diagnosticProfile(r.path);
      const finding = r.path.endsWith("-nested-imports.js") ? "Two unhandled import rejections after Promise conversion"
        : r.path.endsWith("-empty-str-is-valid-assign-expr.js") ? "One unhandled import rejection for an empty specifier"
        : r.path === coveredPath ? "Three unhandled import rejections after parenthesized new operands"
        : r.path === unaryPath ? "Eight unhandled import rejections from unary expressions"
        : r.path.includes("/compound-assignment/left-hand-side-private-reference-") && r.path.endsWith("-exp.js")
          ? "The assignment and the updated private cell both yield 1000 for 10 ** 3. An unbranded receiver throws TypeError"
        : r.path.startsWith("test/language/types/number/S8.5_")
          ? "Exact powers pass. The preceding binary64 value of 2^971 changes the product and fails the comparison"
        : r.path === "test/staging/sm/Iterator/prototype/map/call-next-on-iterator-while-iterating.js"
          ? "Two mapped values alternate with direct reads of the same iterator. Passing requires exact squares of 1 and 3"
        : group === "decoratorYield"
          ? "Node.js rejects @ before yield. The draft forbids yield in strict class code. The modeled alternative permitting the reference completes."
        : group === "intlRelativePhrases" ? "Call 7 formats −1 second. The source and Node.js use the magnitude. Passing the signed number to the default formatter adds a minus sign" + (r.path.includes("/formatToParts/") ? " and one part." : ".")
        : group === "intlTemporalEraDifference" ? "The first PlainDate assertion requires a string beginning with 11. This host returns only the narrow era A. The separate parts assertions test for the presence of the era."
        : group === "intlTemporalWallDifference" ? "The first assertion requires day 30 for a plain December 2011 date and time. The observed display for Pacific/Apia has day 31. A UTC control checks the formatter pattern."
        : group === "intlTemporalLimitDifference" ? "Formatting the minimum ISO PlainDate throws RangeError before the first display assertion. The civil projection uses the year of the era and does not clip the input to the legacy Date range."
        : group === "intlTemporalWeekdayDifference" ? "These weekday cases stop at the first lower-bound formatting call with RangeError. Independent checks use dates separated from the endpoints by whole Gregorian cycles."
        : group === "intlTemporalArabicDifference" ? "The maximum date is rendered with Arabic-Indic digits and passes both checks. The first lower-bound request then throws RangeError."
        : group === "intlNamedZoneAlias" ? "The canonical-tz tests retain the registered input identifier. With primary identifiers the first mismatches are Australia/Sydney for Australia/Canberra and UTC for Etc/GMT."
        : group === "intlClockAlias" ? "Kolkata and Calcutta give the same formatted instant. The old primary name fails the third check, the new primary name would fail the second and preserving each identifier satisfies all three."
        : group === "intlZoneCase" ? "After 66 matching spellings the primary-name implementation replaces America/Argentina/Buenos_Aires with America/Buenos_Aires."
        : group === "intlCalendarFallback" ? "Calendar replacement maps islamic to islamic-tbla in the proposal. The runtime keeps islamic, outside the test’s accepted set."
        : group === "intlCalendarExtra" ? "The English locale accepts islamic-rgsa as an additional calendar. Keeping it changes the second assertion even with calendar replacement enabled."
        : group === "intlHourDefault" ? "The Japanese locale uses h12 with hour12 enabled. The test assumes h11. Its first 23 assertions succeed before this preference affects the result."
        : group === "intlCivilEra" ? "Two distinct islamic-civil era codes share the displayed label AH on this host. A Set of those labels has size one. The uniqueness check needs distinct translations for the two codes."
        : group === "intlLunarCompareDifference" ? "Intl displays day 30 while Temporal reports day 29 on 2030-03-03 in the Chinese calendar. The first mismatch follows 1,186 passing assertions. The two APIs need matching calendar data for the comparison to hold."
        : group === "intlCatalogEra" ? "The proposal yields 16 canonical calendar identifiers. The runtime also returns islamic and islamic-rgsa"
        : group === "intlDurationPower" ? "The test assumes that raising 2 to the 32nd power returns 4294967296. At the preceding binary64 value, subtracting one produces a noninteger that fails duration validation."
        : group === "stringReplaceMath" ? "The replacement would contain 2^35 UTF-16 units. With exact Math.pow the test expects 2^36 and catches its own failed assertion. These two modes have Lean diagnostics only. No engine allocation is attempted."
        : group === "smInnerCaller" ? "Legacy caller access reveals the first async function in sloppy mode. Its failed assertion rejects the first promise. Strict Script evaluation produces two unhandled TypeErrors."
        : group === "temporalWallLimit" ? "The draft needs valid times on both sides of an empty gap. At least one side is impossible here. The guarded interpretation and the observed engine throw RangeError for every call."
        : group === "intlNumberLimits" ? "The same boundary integer formats as infinity in decimal and as a finite value in hexadecimal. The first six comparisons pass before the hexadecimal assertion fails. The proof characterizes the rounding choices that would satisfy all twelve comparisons."
        : group === "smTypedStable" ? "For all integer lengths from 3 through 4096, stable sorting preserves the original order of the first three equal-key elements. The Script computes each length with an implementation-approximated power. An unconstrained length of zero would invalidate the first assertion."
        : group === "smTypedPower" ? "With exact powers of two at exponents 31 and 32 all 160 constructors throw RangeError. An alternative approximation can let the first Int8Array construction succeed."
        : group === "intlCanonicalPower" ? "The negative length built from Math.pow(2, 32) must convert to length zero. A positive length would visit the throwing getter at index 0."
        : r.reason === "Implementation-defined approximation" && (r.path.includes("/isFinite/") || r.path.includes("/isNaN/"))
          ? "Both calls to Math.pow(2, 53) return finite values. The numeric predicate is checked for every finite output."
        : r.reason === "Implementation-defined approximation" && r.path.includes("/concat/Array.prototype.concat_")
          ? "The typed view concatenation proof assumes that every computed remainder is an integer representable by the corresponding unsigned element type. The engine checks each observed divisor separately."
        : r.reason === "Implementation-defined approximation" && r.path.includes("/parseInt/S15.1.2.2_A6.1_")
          ? "These radix loops require exact conversion for the tested integers even in bases that permit an implementation-defined approximation."
        : r.reason === "Implementation-defined approximation" && r.path.includes("/parseInt/S15.1.2.2_A7.")
          ? "These mixed-case parseInt tests require exact results at implementation-approximated radices."
        : r.reason === "Implementation-defined approximation" && r.path.endsWith("/parseInt/S15.1.2.2_A8.js")
          ? "This base-36 suffix loop requires parseInt to convert the prefix 1Z to exactly 71."
        : group === "mathApprox"
          ? (r.path.includes("/hypot/") ? "The norm of 3 and 4 must round to 5."
            : r.path.includes("/pow/") ? "Raising 2 and 1 to −2³¹ must give positive zero and 1, respectively."
            : "Special logarithm cases are fixed. The positive powers must yield exact integer logarithms.") +
            " The next higher value breaks the first approximation-dependent assertion."
        : r.reason === "Implementation-defined approximation"
          ? "Four Math.sin calls checked against the script's 1/65536 threshold in each mode"
        : r.reason === "Proposal difference" && r.path.includes("/TypedArrayConstructors/internals/Set/")
          ? "The immutable buffer rejects canonical numeric keys. Node returns true for the out-of-bounds key 10"
        : r.reason === "Proposal difference" && r.path.includes("/Iterator/prototype/")
          ? (r.path.endsWith("/non-constructible.js")
            ? "Proposal method checked separately. A missing method also throws TypeError when called with new"
            : "Proposal method checked against both the installed and absent cases in the engine realm")
        : r.reason === "Proposal difference" ? "Private field installed on a nonextensible receiver (ES2025), first expected TypeError absent"
        : r.path.endsWith("/template-literal/division-after-template-tail.js")
          ? "Both source getters run. An equivalent spelling of either regular expression changes the assigned text and fails the last comparison"
        : r.path.endsWith("/arrow-function/dflt-params-template-literal-division.js")
          ? "Four arithmetic checks pass. Equivalent RegExp source text can fail the fifth or sixth comparison"
        : r.reason === "Implementation-defined rendering" && r.path.includes("/String/prototype/replace")
          ? "RegExp spelling affects the replacement string or the search string after @@replace is hidden"
        : group === "regExpCaseRendering" ? "Borrowed casing observes different text for two equivalent regular expression sources"
        : group === "regExpFactoryRendering" ? "Intrinsic RegExp construction exposes alternate equivalent source spellings before any subsequent flag checks"
        : group === "smClassCallback" ? "The class comparator throws on the first call. The second assertion requires at least one comparison."
        : group === "smClassNames" ? "The final computed setter depends on the spelling of /x/. The equivalent /[x]/ sends the assignment to a different setter."
        : group === "regExpLiteralRendering"
          ? "Equivalent RegExp source spelling changes the literal comparison"
        : r.reason === "Implementation-defined rendering" && r.path.includes("/statementList/eval-")
          ? "Direct eval returns a RegExp. Equivalent source spelling changes the final toString comparison"
        : group === "functionNativeSpellings" ? "V8 matches all 11 functions. Another permitted spelling of the first bound function fails the matcher."
        : r.reason === "Implementation-defined rendering" ? "V8 spelling accepted, another permitted NativeFunction spelling rejected by the matcher"
        : r.path.includes("/Iterator/prototype/") ? (r.path.endsWith("/argument-validation-failure-closes-underlying.js")
          ? "At 2^53 the engine reaches the throwing next getter, the draft closes first"
          : r.path.endsWith("/argument-effect-order.js") ? "At 2^53 the engine gets next after valueOf, the draft stops first"
          : "At 2^53 the engine returns a helper, the draft throws RangeError")
        : r.path.endsWith("/sort/precise-length-1-no-access.js")
          ? "At length one ES2025 gets and sets index 0. Node and the draft return after reading length"
        : r.reason === "Global binding"
          ? (r.path.endsWith("-switch.js") ? "Both declarations are skipped. The host exposes an extra global property with value undefined"
            : "The host publishes the duplicate function as a global property and returns it as the completion value")
        : r.reason === "Declaration completion"
          ? "All assertions pass. The final statement completes with the newly published global function in sloppy mode"
        : r.reason === "Switch completion" ? "Sloppy completion equals the published function. Strict completion is undefined."
        : group === "intlMissing" ? "The source spells Intl.Segment. When that member is absent, all seven calls throw TypeError before entering a constructor. The script does not exercise Intl.Segmenter."
        : group === "dateClockPair" ? "Paired Date clock reads agree within one displayed second. A two-second gap fails the first assertion."
        : group === "proxyEnumerate" ? "Proxy keys visited as 012. Swapping the first two breaks the for-in check while the iterator still returns the same values."
        : r.reason === "Enumeration order" ? "TypedArray indices visited as 012, another permitted order 021 fails the assertion"
        : r.path === "test/built-ins/Temporal/Now/instant/return-value-value.js"
          ? "Clock enclosure checked per sample. Rewinding or rounding before 1970 can invalidate it"
        : r.path.endsWith("/nan-for-timeout-agent.js") && r.path.includes("/Atomics/waitAsync/")
          ? "A notification before registration wakes no waiter. The same script succeeds if registration happens first"
        : /\/Atomics\/waitAsync\/(bigint\/)?undefined-(for-timeout|index-defaults-to-zero)-agent\.js$/.test(r.path)
          ? "Both waiters must register before notify. A ready counter of two can still leave one waiter behind"
        : r.path.endsWith("/waiterlist-block-indexedposition-wake.js") && r.path.includes("/Atomics/waitAsync/")
          ? "Each waiter must register before its own notification. One may enroll while the other report is pending"
        : r.path.includes("/Atomics/waitAsync/") && r.path.includes("/no-spurious-wakeup-")
          ? "The measured interval must reach 200 ms and the waiter must time out. An earlier value change can yield not-equal"
        : r.path.includes("/Atomics/waitAsync/") && (r.path.endsWith("/true-for-timeout.js") || r.path.endsWith("/returns-result-object-value-is-promise-resolves-to-timed-out.js"))
          ? "The polling loop checks elapsed time before results. A late callback reports Test timed out even with settled waits"
        : r.path.includes("/Atomics/waitAsync/") && r.path.endsWith("/was-woken-before-timeout.js")
          ? "The waiter must enroll before the notification, resume before the time limit and report the expected status"
        : r.path.endsWith("/notify-all-on-loc.js") && r.path.includes("/Atomics/notify/")
          ? "A waiter at another index can time out. Its marker read can precede or follow the store after notification"
        : r.reason === "Edition difference" && r.path.includes("/Atomics/notify/")
          ? "Notification counts only active waiters. The remaining synchronous waits depend on the ES2023 timeout rule"
        : r.path.includes("/Atomics/wait/") && r.path.includes("/no-spurious-wakeup-")
          ? "A synchronous wait needs a measured interval of at least 200 ms and the ES2023 timeout result. A prior change can give not-equal"
        : r.reason === "Edition difference" && r.path.includes("/Atomics/wait/")
          ? "The ES2023 timeout steps remove the waiting agent and return timed-out. The ES2025 synchronous steps leave the initial result unchanged on this trace"
        : r.path.includes("/Atomics/notify/notify-in-order") || r.path.endsWith("/waiterlist-order-of-operations-is-fifo.js")
          ? "FIFO applies to the wait list. Each worker can announce readiness before it joins that list"
        : r.reason === "Host assumption" && /\/(?:notify-renotify-noop|was-woken-before-timeout|undefined-index-defaults-to-zero)\.js$/.test(r.path)
          ? "The signal can arrive before the worker starts waiting. Timed checks also depend on elapsed time after the notification"
        : r.reason === "Host assumption" && /\/Atomics\/(notify|wait)\//.test(r.path)
          ? "The readiness counter can advance before wait-list registration. A single notification may wake fewer agents than expected"
        : r.path === "test/built-ins/TypedArray/prototype/set/BigInt/typedarray-arg-set-values-same-buffer-same-type-resized.js"
          ? "A refused grow leaves BigInt elements in the view. The fallback expects Number values, so the first comparison fails"
        : r.reason === "Host assumption" && r.path.endsWith("allocation-limit.js")
          ? "Both sizes pass ToIndex. The assertions require the host to refuse the 7 PiB and 2^53 - 1 byte requests"
        : r.reason === "Host assumption" && r.path.endsWith("result-from-tostring-on-each-value.js") && r.path.includes("/TypedArray/prototype/join/")
          ? "Both joins agree if Number formatting stays consistent across calls, including the value 2^53"
        : r.reason === "Host assumption" && r.path.includes("/TypedArray/prototype/toLocaleString/")
          ? "The length is captured before conversion and each element is read live. The expected text assumes ASCII decimal digits for the small integers"
        : r.reason === "Host assumption" && /\/(?:index-(?:bigger-or-eq-than|smaller-than-minus)-length|length-excessive-throws)\.js$/.test(r.path) && r.path.includes("/TypedArray")
          ? "Power evaluation produces the indicated exact number. Single-byte views also assume the host refuses the oversized allocation."
        : r.reason === "Host assumption" && /\/TypedArray\/prototype\/sort\/(?:BigInt\/)?comparefn-call(?:s|-throws)\.js$/.test(r.path)
          ? "A sort comparison occurs. If the test logs calls, the log fits in an array."
        : r.reason === "Host assumption" && r.path.endsWith("/TypedArray/prototype/sort/sort-tonumber.js")
          ? "At least one sort comparison occurs. The argument covers every permitted output permutation after detachment."
        : r.reason === "Host assumption" && /\/TypedArray\/prototype\/sort\/comparefn-(?:grow|shrink)\.js$/.test(r.path)
          ? "A comparison resizes the backing store. Growth assumes numeric order. Shrinkage admits any permutation."
        : r.reason === "Host assumption" && /\/Array\/prototype\/sort\/comparefn-(?:grow|shrink)\.js$/.test(r.path)
          ? "A comparison resizes the store during Array.prototype.sort. Growth assumes numeric order. Shrinkage admits any permutation."
        : r.reason === "Host assumption" && /\/Array\/prototype\/toLocaleString\/(?:resizable-buffer|user-provided-tolocalestring-(?:grow|shrink))\.js$/.test(r.path)
          ? "Borrowed locale conversion observes each live element, assuming ASCII digits for the numeric strings."
        : r.reason === "Host assumption" && /\/Array\/prototype\/toLocaleString\/S15\.4\.4\.3_A[13]_T1\.js$/.test(r.path)
          ? "The host separator allows the locale result to fit in an ECMAScript string after all element calls."
        : r.reason === "Host assumption" && /\/Array\/prototype\/toLocaleString\/primitive_this_value(?:_getter)?\.js$/.test(r.path)
          ? "The host separator fits the result of both strict boolean receiver tests."
        : r.reason === "Host assumption" && /\/Array\/prototype\/(?:map|slice|splice|toReversed|toSorted|toSpliced|with)\/(?:create-.*-invalid-len|length-exceeding-array-length-limit)\.js$/.test(r.path)
          ? "Powers of two in the source are exact. The proof distinguishes excessive array lengths from the safe integer limit."
        : r.reason === "Host assumption" && group === "arrayHigh"
          ? "Exponentiation gives exactly 2^53. The proof follows the length write and any preceding sparse property changes."
        : r.reason === "Host assumption" && group === "arrayHighList"
          ? "Exponentiation gives exactly 2^53. The proof checks the copied list and the exact sparse keys read, moved or deleted."
        : r.reason === "Host assumption" && ["sort/S15.4.4.11_A5_T1.js","sort/precise-comparefn-throws.js","toSorted/comparefn-stop-after-error.js"].some(s => r.path.endsWith("/Array/prototype/"+s))
          ? "Reaching the throwing comparison requires an implementation schedule with sufficiently many comparisons."
        : r.reason === "Host assumption" && r.path.endsWith("/Array/prototype/toSorted/comparefn-called-after-get-elements.js")
          ? "Comparison counts depend on the host schedule. A throwing getter during collection preempts every comparison."
        : r.reason === "Host assumption" && r.path.endsWith("/Array/prototype/sort/bug_596_1.js")
          ? "Counting both object conversions depends on at least one default comparison."
        : r.reason === "Host assumption" && r.path.endsWith("/Array/prototype/sort/delete-holes.js")
          ? "The expected write order needs a comparison, ascending output and successful buffer resizes. The initial deletion fails in either order."
        : r.reason === "Host assumption" && group === "arrayWithLimits"
          ? "The integer derived from exponentiation must lie outside the array bounds after index conversion."
        : r.reason === "Host assumption" && group === "arraySparseExit"
          ? "The exponentiation result must give the array-like length and the getter keys used by the throwing prefix."
        : r.reason === "Host assumption" && group === "arraySparseProxy"
          ? "The power of two gives the high keys used by the proxy traps before reverse throws."
        : r.reason === "Host assumption" && group === "arraySparseSplice"
          ? "The power of two determines the clipped length and the species allocation before splice throws."
        : r.reason === "Host assumption" && group === "arrayJoinNumbers"
          ? "The host must choose the expected shortest decimal spelling for the numbers observed in the four joins."
        : r.reason === "Host assumption" ? "Successful with bounded monotone readings that advance beyond 100 ms"
        : r.path === "test/language/statements/async-function/evaluation-body.js"
          ? "Missing Promise executor leaves a TypeError rejection after the assertion passes"
        : r.path.endsWith("/optional-chaining/member-expression-async-identifier.js")
          ? "Five comparisons and $DONE() succeed. Reading ?.y before await leaves a rejected promise unhandled"
        : r.reason === "Unhandled rejection" ? "One unhandled rejection remains"
        : r.path.endsWith("/rejection-order.js") ? "Parent before leaf in the Module goal (ES2025)"
        : r.path.endsWith("/detached-buffer.js") ? "TypeError after detachment, buffer identity preserved"
        : r.path.includes("/DataView/") ? "TypeError on an attached, out-of-bounds view"
        : regExpPairDiagnostic(r.path) ?? stringDiagnostic(r.path) ?? "A new promise wraps the callback result";
      lines.push("| [`" + r.path.replace(/^test\/(?:built-ins\/)?/, "") + "`](" + link + r.path + ") | " +
        r.reason + " | " + finding + " |");
    }
  }
  return lines.join("\n") + "\n";
}

export function publish({ summary, rows }, series, report, folder, record, proposal) {
  const svg = graph(summary, series);
  const byOutcome = outcomeGraph(summary, rows);
  const pages = sourcePages(summary, rows);
  const doc = markdown(summary, series, pages);
  for (const file of readdirSync(join(project, "docs/test262"))) {
    if (file.startsWith("proved-") && file.endsWith(".md")) {
      assert.ok(pages.some(p => p.file === file), "obsolete source list " + file);
    }
  }
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const historyPath = "test262/composition-history.json";
  const previous = JSON.parse(readFileSync(join(project, historyPath), "utf8"));
  const flow = compositionHistory(previous, summary, record || proposal);
  assert.equal(flow.points[0].date, series.points[0].date, "Test262 and Flow baselines differ");
  const tracked = [
    [historyPath, json(flow)],
    ["docs/test262/composition.svg", compositionGraph(flow)],
    ["test262/history.json", json(series)],
    ["docs/test262/summary.json", json(summary)],
    ["docs/test262/coverage.md", doc],
    ["docs/test262/progress.svg", svg],
    ["docs/test262/outcomes.svg", byOutcome],
    ["docs/test262/differences.md", differences(summary, rows)],
    ...pages.map(({ file, body }) => ["docs/test262/" + file, body]),
  ];
  mkdirSync(folder, { recursive: true });
  const template = readFileSync(join(project, "test262/explorer.html"), "utf8");
  writeFileSync(join(folder, "index.html"), explorer(template, svg, rows, summary.revision, byOutcome));
  writeFileSync(join(folder, "files.json"), JSON.stringify(rows) + "\n");
  writeFileSync(join(folder, "proofs.json"), json(report));
  for (const [file, body] of tracked) {
    const path = join(project, file);
    if (proposal) writeFileSync(join(proposal, file), body);
    else if (record) writeFileSync(path, body);
    else assert.ok(readFileSync(path, "utf8") === body, "stale generated file " + file);
  }
}
