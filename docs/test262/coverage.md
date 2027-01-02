# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean and Node.js agreed in every required mode for **50,750 of 54,112 files** (93.7870%). The 3,362 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

**11 files** (22 variants) need distinct reference data for the region search. The [region checks](../../test262/intl-region.mjs) inspect those references separately.

**41 files** (82 variants) assume [locale symbols and sign patterns](../../lean/ObjectIntlSignLocale.lean) for de-DE, en-US, ja-JP, ko-KR and zh-TW. The host checks the patterns with independent numbers.

**10 files** (20 variants) use the [scientific and engineering notation data](../../lean/ObjectIntlExponentNotation.lean) for decimal and exponent separators and exponent signs.

**10 files** (20 variants) use the [compact notation data](../../lean/ObjectIntlCompactProfile.lean) for five locales. The theorem assumes these affixes, exponent thresholds and punctuation. Host replays check the same fixtures and all 26 calls per file.

**6 files** (12 variants) use finite [grouping data](../../lean/ObjectIntlGroupingRender.lean) for English, German and Indian formatting. The host checks grouping widths, punctuation and compact suffixes.

**4 files** (8 variants) require checked collation defaults, optional key support or date and time pattern constraints for testOption.

**9 files** (18 variants) use a verified short canonical default locale and stable lookup results when the setter probes call Intl constructors.

**1 file** (2 variants) checks all sanctioned unit pairs assuming that the default locale keeps the integer part intact and supplies a nonempty unit part. A separate formatToParts pass checks these assumptions.

**2 files** (4 variants) check currency conversion and missing options with the native default locale restricted to the validated language-tag grammar.

**2 files** (3 variants) with explicit garbage collection. The proofs assume collection preserves all reachable state, including closures, arguments and suspended frames. The iteration case also assumes dynamic compilation of the accepted functions. A dedicated child calls the host collector.

**1 file** (2 variants) requires finite current times and a time zone registry with no identifier or alias named `invalid`. Both conditions are checked on the pinned host.

**3 files** (6 variants) depend on best fit retaining the requested day period, fractional second precision or time zone name. Fresh formatters check that condition in each realm.

**2 files** (4 variants) compare array and direct numeric rendering under a stable response for identical requests.

**3 files** (6 variants) require exact Math.pow(2, 24) and room for braced Unicode escapes with 16,777,216 leading zeroes.

**1 file** (2 variants) assumes exact Math.pow(2, 15) and capacity for 49,152 arguments and 98,304 UTF-16 units. Both bulk calls are checked in each mode.

**1 file** (2 variants) checks the RegExp source used in string addition and traces the assertions inside all five guarded calls.

**2 files** (4 variants) check the invalid parse of [object Object] and trace getYear and setYear under UTC.

**2 files** (4 variants) test omitted arguments and reverse comparison across 34 localeCompare calls per mode under an explicit unit-scale premise.

**1 file** (2 variants) checks Math.pow at (2, 54) and (2, 53) before coercing a replacement cursor, applying ToLength and advancing it by one.

**1 file** (2 variants) uses exact exponentiation at 2 ** 32 before walking the out-of-range RegExp cursors in both modes.

**1 file** (2 variants) checks negative lastIndex with exact Math.pow at (2, 32) and (2, 40). Both values are checked in the test realm.

**1 file** (2 variants) assumes stable default locale data without forced two-digit hours. Both modes check the hour width before running.

**15 files** (30 variants) assume consistent number and list formatting in en, the colon for numeric times and exact 10 to the ninth power when fractional composition requires it.

**15 files** (30 variants) assume consistent number and list formatting in en, at most 65,536 parts per number, the colon for numeric times and exact 10 to the ninth power when fractional composition requires it.

**3 files** (6 variants) assume consistent number and list formatting in en, the colon for numeric times and exact 10 to the ninth power.

**1 file** (2 variants) assumes consistent number and list formatting in en, the same numbering system and no mandatory two-digit hours.

**6 files** (12 variants) use Temporal duration conversion and consistent formatting patterns. One compares part arrays with at most 65,536 parts per formatted number. Two use a parts helper on strings and also have a separate equality check.

**4 files** (8 variants) assume consistent formatting in en or es with Latin digits, one-digit hours, a colon clock separator, ungrouped small numbers and preserved list order.

**2 files** (4 variants) check the first era part or its absence for six Temporal values, both singly and in ranges.

**4 files** (8 variants) compare Date and Temporal projections across seven formatter settings for single values and equal ranges.

**5 files** (10 variants) check 120 calls per mode for single and combined styles on five Temporal inputs, conditional on the selected en-US patterns and Pacific/Apia support.

**4 files** (8 variants) compare single and range formatting of plain Temporal values against reference controls in a UTC host, with Pacific/Apia specified explicitly.

**1 files** (2 variants) verify the availability guard and long weekday comparisons against the UTC legacy date.

**1 files** (2 variants) check Dangi related years through Temporal and Intl with the same UTC anchors.

**1 files** (2 variants) compare UTC calendar fields in 12 calendars over 101 January seeds. The proof assumes the shared calendar and presentation data described by the model.

**4 files** (8 variants) check mixed Temporal and numeric date ranges, including conversion order before a TypeError.

**4 files** (8 variants) check direct ZonedDateTime rejection and toLocaleString under the pinned default locale.

**3 files** (6 variants) cover Temporal range type and calendar errors. The two calendar cases assume Japanese calendar support and a Gregorian default.

**20 files** (40 variants) check six time zone name styles on Plain values under observed en-US, UTC and numeric pattern conditions.

**4 files** (8 variants) compare the same clipped time within one formatter and assume consistent parts for that time.

**2 files** (4 variants) assume the English range pattern scan stops before comparing milliseconds. Preflight checks UTC and visible collapse on a separate pair.

**2 files** (4 variants) assume a UTC clock with room for a date update. Both endpoint orders use the mutated Date value.

**3 files** (6 variants) check both endpoint conversions and the result type independently of localized output.

**1 file** (2 variants) requires the observed locale to supply the checked NaN parts.

**4 files** (8 variants) check null-prototype locale options under explicit locale and collation conditions.

**3 files** (6 variants) require stable default collation on the tested strings, verified on fresh collators.

**3 files** (6 variants) check independent Segmenter iterators on one-unit ASCII boundaries.

**2 files** (4 variants) depend on the number of spans at the requested segment granularities. Preflight checks these conditions for the default locale.

**1 file** (2 variants) depends on the segmentation of `a c` in the default locale. Preflight checks the span lengths for all four calls.

**1 files** (2 variants) depends on the first word boundary of the converted strings for English. Preflight checks those widths.

The French plural selection proof assumes the CLDR 48 category rule for six rounded values. In a separate probe, Node.js v26.15.1 omits both fraction fields from compact `resolvedOptions()`. The Script checks the selected categories.

**2 files** (4 variants) derive the order of cardinal plural categories in seven languages and two English range results under CLDR 48 rules. Both modes probe the required categories and English range entry.

**2 files** (4 variants) check script direction and maximization assuming the indicated CLDR 48 script metadata and absence of a likely-subtag mapping for the long language tag.

**5 files** (10 variants) depend on the locale data used for fallback and collation. A preflight checks the required prefix or best-fit matches and data rows. Ordering of the collation list is proved for arbitrary permitted data and is excluded from this count.

**3 files** (6 variants) check likely subtags under the CLDR 49 rows used by the proof. The preflight and a separate trace cover 318 assertions in each Script mode. Node.js 26.15.1 minimizes und-CW to pap. Node.js 25.2.1 leaves it unchanged, although both maximize it to pap-Latn-CW.

**1 file** (2 variants) checks 266 assertions on grandfathered locale identifiers using explicit CLDR 49 data assumptions.

**6 files** (12 variants) check Collator keyword resolution with a separate trace of all 59 assertions per mode. Node.js 26 handles caseFirst, numeric and collation overrides.

**3 files** (6 variants) trace 20 legacy RegExp properties after each of five Intl constructions and require the absence of $*.

**2 files** (4 variants) compare the stable sort order obtained from bound, direct and localeCompare calls. The cross-instance proof requires compatible signs for the 5,202 pairs used by the controls.

**1 file** (2 variants) check positive zero on 27 pairs of distinct, canonically equivalent strings.

**3 files** (6 variants) check explicit punctuation options, three locale defaults and 18 comparisons under measured weights and result magnitudes.

**3 files** (6 variants) compare 1,877 ordered pairs per mode for alphabet, phonebook and search profiles.

**1 file** (2 variants) check stable filter results across four locales and four search sensitivities.

**2 files** (4 variants) check numeric and case-first preferences, with and without explicit options.

**1 file** (2 variants) check repeated sorts and ignored keys under 6,525 measured comparison signs per mode.

**1 file** (2 variants) check the descriptors on the resolved settings of an Intl.Collator instance, including restoration and deletion in the property helper.

**6 files** (12 variants) check 56 locale-specific string conversions per mode against the Unicode 17 case tables.

**1 file** (2 variants) check 141 Lithuanian casing assertions per mode, including the combining marks between each soft-dotted character and a dot above.

**3 files** (6 variants) compare formatting across primitive methods, bound functions and array callbacks for 42 settings per mode.

**2 files** (4 variants) check exact BigInt formatting with the English and German symbols and grouping.

**2 files** (4 variants) check the two fraction-digit options across currency and notation settings.

**1 file** (2 variants) checks each failure stage and the original exception identity for NumberFormat rounding options.

**2 files** (4 variants) check both supported calendar and numbering-system options after locale filtering.

**2 files** (4 variants) check numbering system selection, casing and precedence

**1 file** (2 variants) checks all 78 decimal numbering systems with ten digit values each.

**3 files** (6 variants) check fraction and significant-digit rounding on strings and converted numbers.

**1 file** (2 variants) checks all 42 combinations of rounding priority and digit options.

**3 files** (6 variants) exercise decimal strings, signed zero and percent scaling with English locale data.

**2 files** (4 variants) check non-finite English output, regular expression searches and argument coercion.

**7 files** (14 variants) verify speed unit formatting and the relationship between text and parts under checked locale data.

**4 files** (8 variants) check Japanese and Traditional Chinese speed formats with sampled separators.

**2 files** (4 variants) compare ignored Unicode extensions against base requests

**2 files** (4 variants) check percent scaling and precision in number parts

**3 files** (6 variants) track number range collapse and part origins

**1 file** (2 variants) rebuild formatted numbers from their parts

**1 file** (2 variants) inspect default number format descriptors

**1 file** (2 variants) inspect relative time part descriptors

**6 files** (12 variants) cover English day periods over 24 UTC hours and five transitions in each width.

**2 files** (4 variants) check English fractional seconds and the ordered UTC minute and second parts.

**2 files** (4 variants) check fractional seconds across ranges under an observed English separator policy.

**4 files** (8 variants) assume en with Latin digits, unpadded hours, a colon separator, short day labels and the two-element unit pattern.

**6 files** (12 variants) assume [English numbering data](../../test262/README.md#english-numbering-data). The harness checks the default system, support and shared formatting results where used.

**16 files** (32 variants) use [catalog data](../../test262/README.md#catalog-data). These depend on the advertised identifiers, the services that accept them and the pinned helper data.

**3 files** (6 variants) use [locale alias data](../../lean/Test262IntlTagAlias.lean) for the first replacement of `lud` and the current CLDR 48 replacement of `est`. The engine checks the selected values before replay.

**2 files** (4 variants) assume the [RFC 6497 field grammar](https://www.rfc-editor.org/rfc/rfc6497#section-2.2). Lean also [checks the printed UTS #35 form](../../lean/ObjectIntlTransformDifference.lean), which rejects 22 inputs accepted by the helper and the engine.

**5 files** (10 variants) use [finite CLDR 48 tables](../../lean/Test262IntlTagBase.lean) for language tags, likely subtags and canonical region replacements.

**3 files** (6 variants) require [optional Intl.Locale preferences](../../lean/Test262IntlPreference.lean). The host checks the case order or numeric getter and preservation of its extension before running each Script.

**4 files** (8 variants) check [constructor locale lists](../../lean/Test262IntlConstructorLocales.lean). The proofs assume the observed support for the listed locales and the same choices of the default or first supported locale for the two matchers on these inputs.

**7 files** (14 variants) compare [Intl subclasses](../../lean/Test262IntlSubclass.lean) with their parent services. The [callback comparisons](../../lean/Test262IntlSubclassMethod.lean) also use derived receivers. Formatting, order, plural selection and segment boundaries are assumed stable for identical inputs.

**2 files** (4 variants) compare [boxed and omitted options](../../lean/Test262IntlOptionBox.lean) under stable locale data and, for DateTimeFormat, a stable default time zone.

**1 file** (2 variants) checks [omitted DateTimeFormat options](../../lean/Test262IntlEmptyOptions.lean) assuming the default English pattern returns a stable own year field.

**3 files** (6 variants) check [fresh resolved option records](../../lean/Test262IntlSnapshot.lean) with an en-US resolution premise for ListFormat, RelativeTimeFormat and Segmenter.

**2 files** (4 variants) use [locale data for Intl records](../../test262/README.md#locale-data-for-intl-records). The checks require an en-US DisplayNames result or a defined text direction for en.

The [nonempty locale list](../../test262/README.md#nonempty-locale-lists) premise applies to **2 files** (4 variants) on time zones and collations.

For **16 files** (32 variants) on [ListFormat](../../test262/README.md#list-patterns), the proofs assume the measured separators for the English and Spanish input lists.

The total includes **30 files** (60 variants) on [decimal rounding](../../test262/README.md#decimal-rounding). Lean checks every decimal row. Digits, sign affixes and separators depend on measured locale data. Each of the four numbering systems must be exercised.

Within these totals, **15 files** (30 variants) on `supportedLocalesOf` require [measured locale availability](../../test262/README.md#locale-availability). The proofs derive filtering from the support of individual tags. The host supplies the locale data.

The totals combine several specification editions. The following profiles use a separate native runtime. Other credited files use Node.js v25.2.1.

| Native feature | Node.js | Files | Executions |
| --- | --- | ---: | ---: |
| Temporal | v26.15.1 | 5,685 | 11,370 |
| Map and WeakMap insertion | v26.15.1 | 72 | 142 |
| Unicode 17 emoji strings | v26.15.1 | 5 | 10 |
| Collation option precedence | v26.15.1 | 3 | 6 |
| Locale minimization after adding likely subtags | v26.15.1 | 1 | 2 |
| Unicode 17 case mappings for all 65,536 UTF-16 code units | v26.15.1 | 1 | 2 |
| Intl numbering system resolution and catalogs including `tols` | v26.15.1 | 11 | 22 |
| Intl.PluralRules defaults, option reads and result order | v26.15.1 | 8 | 16 |
| Iterator.concat | v26.15.1 | 39 | 78 |
| ShadowRealm proposal (`--harmony-shadow-realm`) | v25.2.1 | 57 | 114 |
| Immutable ArrayBuffer proposal (`--js-immutable-arraybuffer`) | v26.15.1 | 61 | 122 |

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 22,522 | 1,486 | 24,008 | 93.8104% | 44,738 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 23,469 | 519 | 23,988 | 97.8364% | 44,256 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 2,944 | 492 | 3,436 | 85.6810% | 5,888 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 689 | 798 | 1,487 | 46.3349% | 1,335 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 1,007 | 67 | 1,074 | 93.7616% | 1,254 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 119 | 0 | 119 | 100.0000% | 236 | 236 |
| **All files** | 50,750 | 3,362 | 54,112 | 93.7870% | 97,707 | 103,972 |

## Expected outcomes

![Proved share of files by expected outcome](outcomes.svg)

Lean checked **51,675 files** (99,292 mode variants) including those with a missing or differing engine result. The table and milestone history count only files with a matching result in every required mode.

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 45,924 | 3,301 | 49,225 | 93.2941% | 88,750 | 94,907 |
| Syntax or early error | 4,754 | 59 | 4,813 | 98.7742% | 8,859 | 8,965 |
| Resolution error | 33 | 1 | 34 | 97.0588% | 33 | 34 |
| Runtime exception | 39 | 1 | 40 | 97.5000% | 65 | 66 |

## Composed executions

![Files with both a Test262 proof and a Flow execution](composition.svg)

The [milestones](../../test262/composition-history.json) count proved files after parsing, including module resolution. Parse rejections have their own proof below. The [method](../../test262/README.md#composed-executions) explains the first six reconstructed points.

For **38,646 files** (74,576 mode variants), Lean also checked a [Flow stack machine execution](../../examples/flow/README.md#test262-script-agreement) on the same source. Each file contributes once to the totals above.

| Test262 profile | Files | Mode variants |
| --- | ---: | ---: |
| `dateSetter` | 33 | 66 |
| `iteratorClosure` | 11 | 22 |
| `iteratorLazy` | 4 | 8 |
| `uint8Guard` | 4 | 8 |
| `uint8GuardConstructor` | 6 | 12 |
| `uint8GuardDetach` | 4 | 8 |
| `uint8Brand` | 2 | 4 |
| `uint8Encode` | 4 | 8 |
| `uint8Decode` | 2 | 4 |
| `uint8DecodeArray` | 12 | 24 |
| `assignProxy` | 3 | 6 |
| `assignProxyCompare` | 1 | 2 |
| `dateGetter` | 36 | 72 |
| `iteratorInputs` | 16 | 32 |
| `uint8Hex` | 5 | 10 |
| `uint8HexArray` | 5 | 10 |
| `typedImmutableUint8` | 0 | 0 |
| `typedImmutableBufferConversions` | 2 | 4 |
| `assignArray` | 1 | 2 |
| `assign` | 27 | 54 |
| `assignCompare` | 1 | 2 |
| `numberFormat` | 37 | 74 |
| `iteratorConsumer` | 2 | 4 |
| `typedImmutableDataView` | 11 | 22 |
| `typedImmutableBufferCopy` | 2 | 4 |
| `typedImmutableBufferSlice` | 2 | 4 |
| `typedImmutableBufferSliceDetach` | 4 | 8 |
| `protoRealm` | 38 | 76 |
| `iteratorInner` | 4 | 8 |
| `iteratorCounter` | 2 | 4 |
| `iteratorCounterArray` | 1 | 2 |
| `iteratorLimit` | 1 | 2 |
| `iteratorLimitArray` | 2 | 4 |
| `typedImmutableBufferBrand` | 3 | 6 |
| `typedImmutableBufferMethod` | 6 | 12 |
| `typedImmutableBufferSurface` | 3 | 6 |
| `typedImmutableBufferConstructor` | 2 | 4 |
| `typedImmutableBufferProtect` | 3 | 6 |
| `typedImmutableBufferDetach` | 1 | 2 |
| `typedImmutableBufferReentry` | 1 | 2 |
| `typedImmutableAtomic` | 9 | 18 |
| `arraySetter` | 9 | 18 |
| `syncEvalParams` | 40 | 40 |
| `iteratorBrand` | 3 | 6 |
| `iteratorProperty` | 7 | 14 |
| `iteratorLineage` | 2 | 4 |
| `atomicLockFreeBig` | 1 | 2 |
| `atomicLockFree` | 0 | 0 |
| `atomicLockFreeStable` | 1 | 2 |
| `atomicPauseConstructor` | 1 | 2 |
| `atomicPause` | 1 | 2 |
| `atomicRetry` | 4 | 8 |
| `arrayLiteral` | 10 | 20 |
| `iteratorObserver` | 3 | 6 |
| `labelAwait` | 2 | 4 |
| `labelYield` | 2 | 2 |
| `labelBreak` | 1 | 2 |
| `descriptorFlow` | 18 | 36 |
| `descriptorFlowHelper` | 14 | 28 |
| `descriptorRecoveryHelper` | 43 | 86 |
| `uriReject` | 46 | 92 |
| `atomicCellTyped` | 18 | 36 |
| `atomicCell` | 10 | 20 |
| `atomicReject` | 9 | 18 |
| `atomicRevalidate` | 0 | 0 |
| `atomicPermit` | 2 | 4 |
| `atomicCapturedDetach` | 0 | 0 |
| `atomicCaptured` | 0 | 0 |
| `atomicViews` | 16 | 32 |
| `atomicStoreViews` | 2 | 4 |
| `arrayJoin` | 17 | 34 |
| `operatorTables` | 46 | 92 |
| `iteratorFrom` | 7 | 14 |
| `iteratorFromArray` | 4 | 8 |
| `computedAsync` | 9 | 18 |
| `computedCoerce` | 4 | 8 |
| `computedNumeric` | 1 | 2 |
| `arraySpeciesCapture` | 7 | 14 |
| `resourceStack` | 49 | 98 |
| `asyncAtomicBoundary` | 2 | 4 |
| `arraySpeciesProbe` | 5 | 10 |
| `iteratorBox` | 3 | 6 |
| `asyncAtomicFast` | 8 | 16 |
| `asyncAtomicExpiry` | 2 | 4 |
| `arraySpeciesProperty` | 4 | 8 |
| `arraySpeciesEditProperty` | 4 | 8 |
| `memberIdentifier` | 49 | 98 |
| `iteratorConcatSequence` | 3 | 6 |
| `iteratorConcatArray` | 2 | 4 |
| `iteratorConcatSteps` | 2 | 4 |
| `numericPrefix` | 51 | 102 |
| `atomicNotify` | 1 | 2 |
| `atomicNotifyNaN` | 1 | 2 |
| `asyncAtomicNotify` | 3 | 6 |
| `asyncAtomicDeadline` | 1 | 2 |
| `atomicAgent` | 8 | 16 |
| `asyncAtomicAgent` | 10 | 20 |
| `arrayIntrinsic` | 1 | 2 |
| `legacyAccessors` | 38 | 76 |
| `legacyAccessorsHelper` | 16 | 32 |
| `dateBrand` | 52 | 104 |
| `iteratorConcat` | 18 | 36 |
| `iteratorConcatOpen` | 6 | 12 |
| `iteratorConcatShape` | 5 | 10 |
| `iteratorConcatMeta` | 3 | 6 |
| `iteratorArrayMeta` | 4 | 8 |
| `iteratorArrayCtor` | 1 | 2 |
| `iteratorMembers` | 1 | 2 |
| `iteratorMembersProperties` | 13 | 26 |
| `iteratorAsyncMeta` | 3 | 6 |
| `iteratorAsyncCtor` | 1 | 2 |
| `atomicImmediate` | 4 | 8 |
| `asyncAtomicImmediate` | 8 | 16 |
| `arrayCoercion` | 8 | 16 |
| `arraySigned` | 3 | 6 |
| `asyncSourceIndirect` | 1 | 2 |
| `asyncSourceRefusal` | 1 | 2 |
| `asyncSourceAwait` | 1 | 2 |
| `iteratorDraftMethods` | 0 | 0 |
| `iteratorJoinConstructor` | 0 | 0 |
| `asiCall` | 11 | 22 |
| `asiFlow` | 56 | 112 |
| `yieldAssignment` | 48 | 96 |
| `yieldDelegate` | 39 | 78 |
| `update` | 56 | 112 |
| `asyncDynamicIndirect` | 1 | 2 |
| `asyncDynamicEval` | 1 | 2 |
| `asyncDynamicUpdate` | 1 | 2 |
| `asyncDynamicCycle` | 0 | 0 |
| `arrayIteratorTag` | 2 | 4 |
| `arrayIteratorProperty` | 1 | 2 |
| `iteratorProps` | 6 | 12 |
| `iteratorMetadata` | 4 | 8 |
| `iteratorDispose` | 3 | 6 |
| `iteratorDisposeMetadata` | 3 | 6 |
| `arrayJoinGrowth` | 2 | 4 |
| `arrayBare` | 1 | 2 |
| `yieldRelation` | 2 | 4 |
| `yieldWith` | 1 | 1 |
| `yieldOperand` | 2 | 4 |
| `yieldLiteral` | 2 | 4 |
| `asyncDynamicErrored` | 1 | 2 |
| `asyncDynamicCoerce` | 1 | 2 |
| `atomicAccessBoth` | 18 | 36 |
| `atomicAccessHelpers` | 16 | 32 |
| `atomicAccessTyped` | 25 | 50 |
| `atomicAccess` | 1 | 2 |
| `atomicWaitGate` | 35 | 70 |
| `atomicWaitReceiver` | 17 | 34 |
| `atomicWaitReceiverDetach` | 6 | 12 |
| `arrayBoundary` | 2 | 4 |
| `dynamicArgumentAbrupt` | 1 | 2 |
| `dynamicIntrinsic` | 1 | 2 |
| `dynamicYieldStar` | 1 | 2 |
| `asyncFromHelpers` | 17 | 34 |
| `withMaskSloppy` | 10 | 10 |
| `asyncWithMaskSloppy` | 14 | 14 |
| `arrayPrimitive` | 2 | 4 |
| `arraySequence` | 3 | 6 |
| `arraySequenceConstructor` | 1 | 2 |
| `thisForward` | 30 | 60 |
| `thisForwardSloppy` | 34 | 34 |
| `thisNestSloppy` | 42 | 42 |
| `thisNestStrict` | 24 | 24 |
| `asyncClassBare` | 16 | 32 |
| `dynamicInvoke` | 2 | 4 |
| `dynamicFresh` | 1 | 2 |
| `asyncDynamicReuse` | 2 | 4 |
| `moduleAsyncReuse` | 1 | 1 |
| `asyncDynamicOnce` | 1 | 2 |
| `moduleAsyncDynamicOnce` | 1 | 1 |
| `asyncDynamicOnceScript` | 1 | 2 |
| `asyncDynamicForAwait` | 1 | 2 |
| `asyncDynamicForAwaitGenerator` | 1 | 2 |
| `asyncDynamicYieldPair` | 1 | 2 |
| `asyncDynamicThis` | 1 | 2 |
| `moduleAsyncDynamicMeta` | 1 | 1 |
| `asyncNativeError` | 5 | 10 |
| `numberRadix` | 79 | 158 |
| `radixAlphabet` | 1 | 2 |
| `radixPoison` | 1 | 2 |
| `asyncInterleaved` | 3 | 6 |
| `asyncOptionalAwait` | 1 | 2 |
| `arrayOf` | 10 | 20 |
| `arrayOfHelper` | 1 | 2 |
| `arrayLocked` | 2 | 4 |
| `arrayLockedStrict` | 1 | 1 |
| `arrayLockedSloppy` | 1 | 1 |
| `asyncChainAwait` | 3 | 6 |
| `asyncChainReturn` | 1 | 2 |
| `arrayHiddenIndex` | 1 | 2 |
| `arrayPrototypeIndex` | 1 | 2 |
| `arrayWritableProbe` | 1 | 2 |
| `asyncPrivateCall` | 8 | 16 |
| `asyncRelationBrand` | 1 | 2 |
| `asyncLiteralSuper` | 2 | 4 |
| `arrayShorten` | 2 | 4 |
| `async` | 42 | 84 |
| `dynamicDeferredLeaf` | 0 | 0 |
| `dynamicDeferredLeafSloppy` | 0 | 0 |
| `asyncDeferredAbrupt` | 0 | 0 |
| `generatorArityNames` | 3 | 6 |
| `generatorArity` | 11 | 22 |
| `generatorCaptured` | 6 | 6 |
| `generatorClosed` | 2 | 4 |
| `generatorFrozen` | 2 | 2 |
| `generatorFrozenStrict` | 2 | 2 |
| `generatorFormal` | 3 | 6 |
| `generatorResource` | 1 | 2 |
| `asyncGeneratorResource` | 3 | 6 |
| `asyncDisposeSurface` | 2 | 4 |
| `asyncDisposeDescriptor` | 3 | 6 |
| `asyncDisposeReturn` | 3 | 6 |
| `asyncClose` | 4 | 8 |
| `asyncForYield` | 14 | 28 |
| `asyncTicks` | 4 | 8 |
| `asyncHead` | 1 | 2 |
| `asyncNull` | 1 | 2 |
| `generatorConstructRealm` | 1 | 2 |
| `generatorConstructRealms` | 1 | 2 |
| `generatorAsyncFactoryDynamic` | 2 | 4 |
| `generatorAsyncFactory` | 8 | 16 |
| `generatorAsyncFactoryProperty` | 6 | 12 |
| `generatorAsyncFactoryIntrinsic` | 1 | 2 |
| `generatorAsyncFactoryStar` | 1 | 2 |
| `generatorAsyncFactoryRealm` | 1 | 2 |
| `asyncNamedScopeSloppy` | 6 | 6 |
| `asyncNamedScopeStrict` | 6 | 6 |
| `namedScopeSloppy` | 6 | 6 |
| `namedScopeStrict` | 6 | 6 |
| `asyncYieldFlow` | 7 | 14 |
| `asyncYieldFlowConstructor` | 2 | 4 |
| `yieldIdentifierSloppy` | 8 | 8 |
| `asyncYieldIdentifierSloppy` | 8 | 8 |
| `asyncYieldTicks` | 3 | 6 |
| `asyncYieldMethod` | 8 | 16 |
| `activationImmediate` | 2 | 4 |
| `asyncActivation` | 3 | 6 |
| `asyncActivationSloppy` | 1 | 1 |
| `asyncActivationHelper` | 1 | 1 |
| `generatorFallback` | 1 | 2 |
| `generatorRealm` | 1 | 2 |
| `generatorInit` | 4 | 8 |
| `moduleLocal` | 4 | 4 |
| `moduleAsyncOrder` | 1 | 1 |
| `moduleDeferredReject` | 2 | 2 |
| `moduleDeferredThrow` | 1 | 1 |
| `moduleDeferredMissing` | 1 | 1 |
| `moduleDeferredJSON` | 1 | 1 |
| `moduleDeferredExotic` | 1 | 1 |
| `moduleDeferredTag` | 1 | 1 |
| `moduleDeferredIdentity` | 0 | 0 |
| `moduleDeferredCoordination` | 2 | 2 |
| `moduleDeferredComponent` | 0 | 0 |
| `moduleDeferredDelivery` | 0 | 0 |
| `moduleText` | 5 | 5 |
| `moduleBytes` | 5 | 5 |
| `moduleSchedule` | 1 | 1 |
| `moduleScheduleCycle` | 1 | 1 |
| `moduleCache` | 3 | 3 |
| `moduleAwaitExports` | 1 | 1 |
| `moduleThenExports` | 1 | 1 |
| `moduleImportFailure` | 1 | 1 |
| `moduleImportCatch` | 1 | 1 |
| `moduleDfs` | 1 | 1 |
| `moduleOverlap` | 1 | 1 |
| `moduleResourceScope` | 5 | 5 |
| `moduleResourceHook` | 3 | 3 |
| `moduleObject` | 3 | 3 |
| `moduleShadow` | 4 | 4 |
| `moduleHelper` | 1 | 1 |
| `moduleNoDone` | 1 | 1 |
| `moduleDeclaration` | 1 | 1 |
| `moduleCatch` | 1 | 1 |
| `moduleChain` | 1 | 1 |
| `moduleDeferredCycle` | 4 | 4 |
| `moduleDeferredCycleAsync` | 1 | 1 |
| `moduleSourceExport` | 2 | 2 |
| `moduleSourceRealm` | 3 | 3 |
| `moduleSourceRealmHelper` | 5 | 5 |
| `moduleJSON` | 6 | 6 |
| `moduleJSONProperty` | 3 | 3 |
| `moduleAsyncJSON` | 1 | 1 |
| `arraySize` | 2 | 4 |
| `arraySizeRealm` | 1 | 2 |
| `arraySizeOrder` | 1 | 2 |
| `arraySizeOrderHints` | 1 | 2 |
| `arrayLengthRestore` | 2 | 4 |
| `arrayConfigGuard` | 1 | 2 |
| `generatorAwait` | 8 | 16 |
| `generatorYieldGlobal` | 1 | 1 |
| `generatorGoal` | 5 | 10 |
| `generatorGoalIntrinsic` | 1 | 2 |
| `enumerate` | 55 | 110 |
| `enumerateCompare` | 21 | 42 |
| `literalMethod` | 14 | 28 |
| `literalMethodSloppy` | 11 | 11 |
| `arrayThis` | 6 | 12 |
| `arrayThisSloppy` | 15 | 15 |
| `arrayPrepare` | 14 | 28 |
| `arrayEffects` | 21 | 42 |
| `arrayInherited` | 14 | 28 |
| `arrayZero` | 11 | 22 |
| `arraySparse` | 9 | 18 |
| `arrayOrder` | 8 | 16 |
| `arrayBarrierSloppy` | 9 | 9 |
| `arrayDelete` | 14 | 28 |
| `arrayHolder` | 5 | 10 |
| `arrayFormals` | 4 | 8 |
| `arrayCreated` | 10 | 20 |
| `arrayLive` | 7 | 14 |
| `arrayBrands` | 4 | 8 |
| `arrayEdge` | 3 | 6 |
| `arrayEdgeCompare` | 1 | 2 |
| `arrayHost` | 16 | 32 |
| `arrayNeedle` | 8 | 16 |
| `arrayOffset` | 8 | 16 |
| `arrayProbesSloppy` | 2 | 2 |
| `arrayIncludes` | 2 | 4 |
| `arrayIncludesCompare` | 1 | 2 |
| `arrayAt` | 4 | 8 |
| `arrayCopy` | 9 | 18 |
| `arrayCopyCompare` | 4 | 8 |
| `arrayCopyOrder` | 7 | 14 |
| `arrayBorrow` | 5 | 10 |
| `arrayBorrowCompare` | 1 | 2 |
| `arrayHook` | 8 | 16 |
| `arrayRangeAbrupt` | 7 | 14 |
| `arrayCut` | 4 | 8 |
| `arrayAlphabet` | 8 | 16 |
| `arrayRatings` | 4 | 8 |
| `arraySortInvalid` | 2 | 4 |
| `arraySortHooks` | 1 | 2 |
| `arraySortResize` | 2 | 4 |
| `arraySortPairSloppy` | 1 | 1 |
| `arraySpliceWrites` | 1 | 2 |
| `arraySpliceWritesLog` | 1 | 2 |
| `mathExact` | 103 | 206 |
| `methodTraits` | 100 | 200 |
| `methodReadonly` | 21 | 42 |
| `unicodeDeclarations` | 112 | 224 |
| `classSets` | 108 | 216 |
| `numeral` | 98 | 196 |
| `numeralSloppy` | 2 | 2 |
| `numeralEval` | 1 | 1 |
| `iteratorTrace` | 51 | 102 |
| `iteratorArguments` | 10 | 20 |
| `iteratorShape` | 31 | 62 |
| `iteratorNested` | 6 | 12 |
| `iteratorGuard` | 40 | 80 |
| `iteratorGuardArray` | 8 | 16 |
| `iteratorAccess` | 19 | 38 |
| `iteratorAccessArray` | 3 | 6 |
| `iteratorResume` | 17 | 34 |
| `heritage` | 98 | 196 |
| `iteratorPlan` | 88 | 176 |
| `iteratorStream` | 65 | 130 |
| `iteratorStreamArray` | 4 | 8 |
| `descriptorView` | 106 | 212 |
| `descriptorViewHelper` | 4 | 8 |
| `arrayFlat` | 5 | 10 |
| `arrayFlatCompare` | 9 | 18 |
| `arrayFlatStrict` | 1 | 1 |
| `arrayFlatSpecies` | 1 | 2 |
| `arrayFlatSpeciesCompare` | 3 | 6 |
| `arrayFlatSpeciesProperties` | 1 | 2 |
| `arrayFlatProxy` | 2 | 4 |
| `arrayFlatLike` | 1 | 2 |
| `arrayFlatLikeCompare` | 1 | 2 |
| `arrayFlatTyped` | 2 | 4 |
| `arrayConcatItems` | 1 | 2 |
| `arrayConcatItemsCompare` | 3 | 6 |
| `arrayConcatItemsSloppy` | 1 | 1 |
| `arrayConcatProxy` | 4 | 8 |
| `arrayConcatCreate` | 1 | 2 |
| `arrayConcatCreateProperty` | 2 | 4 |
| `arrayConcatClass` | 1 | 2 |
| `arrayConcatAccess` | 1 | 2 |
| `arrayConcatProto` | 2 | 4 |
| `arrayConcatSparse` | 1 | 2 |
| `globalVisibility` | 12 | 24 |
| `globalVisibilityEval` | 8 | 16 |
| `globalPrimitive` | 7 | 14 |
| `globalPrimitiveSloppy` | 7 | 7 |
| `globalPrimitiveStrict` | 1 | 1 |
| `globalPrimitiveEval` | 1 | 2 |
| `globalIdentity` | 6 | 12 |
| `globalIdentityStrict` | 2 | 2 |
| `globalTop` | 2 | 4 |
| `globalTopSloppy` | 2 | 2 |
| `globalTopStrict` | 3 | 3 |
| `globalLayer` | 3 | 6 |
| `globalLayerSloppy` | 2 | 2 |
| `stringVisit` | 4 | 8 |
| `regExpCaptureReset` | 4 | 8 |
| `stringMatcher` | 3 | 6 |
| `stringReplacePlain` | 4 | 8 |
| `typedImmutableGate` | 5 | 10 |
| `typedImmutableDescriptor` | 1 | 2 |
| `typedImmutableDefine` | 1 | 2 |
| `typedImmutableCreate` | 2 | 4 |
| `typedImmutableSpecies` | 3 | 6 |
| `variableHoist` | 5 | 10 |
| `variableHoistEval` | 1 | 1 |
| `variableGlobal` | 3 | 6 |
| `variableGlobalSloppy` | 1 | 1 |
| `variableFrame` | 3 | 6 |
| `globalConstructor` | 17 | 34 |
| `globalDynamicConstructor` | 1 | 2 |
| `stringGlobal` | 1 | 2 |
| `stringTrimTypes` | 2 | 4 |
| `stringTrimBox` | 3 | 6 |
| `stringTrimJoin` | 1 | 2 |
| `stringTrimCallable` | 1 | 2 |
| `stringAtPrimitive` | 1 | 2 |
| `typedNaNCopy` | 2 | 4 |
| `typedNaNOrigin` | 2 | 4 |
| `typedNaNCompare` | 3 | 6 |
| `callerPolicy` | 47 | 47 |
| `callerPolicyDynamic` | 6 | 6 |
| `callerPolicyStrict` | 2 | 2 |
| `callerLegacy` | 16 | 16 |
| `callerLegacyDynamic` | 5 | 5 |
| `ordinarySine` | 1 | 2 |
| `functionAccess` | 13 | 26 |
| `functionAccessStrict` | 9 | 9 |
| `functionAccessSloppy` | 14 | 14 |
| `strictCaller` | 19 | 19 |
| `strictCallerEval` | 4 | 4 |
| `legacyCaller` | 2 | 2 |
| `stringOverride` | 3 | 6 |
| `stringCustom` | 4 | 8 |
| `typedRABSetTarget` | 1 | 2 |
| `iteratorResizeSlice` | 2 | 4 |
| `iteratorSavedSlice` | 1 | 2 |
| `ordinaryDynamic` | 1 | 2 |
| `ordinaryDynamicSloppy` | 5 | 5 |
| `ordinaryDynamicStrict` | 2 | 2 |
| `ordinaryParameterSloppy` | 12 | 12 |
| `ordinaryComparator` | 1 | 2 |
| `stringFactory` | 6 | 12 |
| `stringGate` | 4 | 8 |
| `stringHint` | 4 | 8 |
| `typedRABSetSource` | 1 | 2 |
| `withEval` | 12 | 12 |
| `withCapture` | 14 | 14 |
| `withCaptureEval` | 1 | 1 |
| `ordinaryWithSloppy` | 12 | 12 |
| `regExpCollect` | 4 | 8 |
| `stringMethod` | 6 | 12 |
| `stringMethodRealm` | 2 | 4 |
| `typedRABBatch` | 3 | 6 |
| `typedRABOrigin` | 1 | 2 |
| `ordinaryResolution` | 21 | 42 |
| `ordinaryResolutionSloppy` | 3 | 3 |
| `ordinaryCompute` | 12 | 24 |
| `ordinaryArguments` | 8 | 16 |
| `ordinaryArgumentsSloppy` | 16 | 16 |
| `regExpMatchOrder` | 1 | 2 |
| `regExpZero` | 5 | 10 |
| `regExpCount` | 4 | 8 |
| `regExpSeries` | 4 | 8 |
| `typedRABBound` | 1 | 2 |
| `typedRABZero` | 1 | 2 |
| `typedCopyOffset` | 1 | 2 |
| `iteratorResizeEdit` | 3 | 6 |
| `ordinaryNew` | 13 | 26 |
| `ordinaryNewProperty` | 2 | 4 |
| `ordinaryReturn` | 16 | 32 |
| `ordinaryReturnSloppy` | 1 | 1 |
| `ordinaryAlias` | 15 | 30 |
| `ordinaryAliasSloppy` | 2 | 2 |
| `regExpWordIterator` | 2 | 4 |
| `regExpWordFallback` | 1 | 2 |
| `regExpMatchPoison` | 2 | 4 |
| `regExpMatchSnapshot` | 2 | 4 |
| `typedRABSlice` | 2 | 4 |
| `typedRABSpecies` | 1 | 2 |
| `typedRABMapSpecies` | 2 | 4 |
| `typedRABCopy` | 2 | 4 |
| `typedRABFill` | 1 | 2 |
| `typedRABFillOne` | 1 | 2 |
| `blockAbrupt` | 2 | 4 |
| `blockKeys` | 3 | 6 |
| `evalSpread` | 0 | 0 |
| `evalArguments` | 6 | 12 |
| `evalOtherRealm` | 1 | 2 |
| `evalSpacing` | 2 | 4 |
| `evalBuiltin` | 5 | 10 |
| `evalBuiltinPrivate` | 1 | 2 |
| `evalBuiltinProperty` | 1 | 2 |
| `evalForeignSloppy` | 1 | 1 |
| `evalInheritedSloppy` | 1 | 1 |
| `evalInheritedStrict` | 1 | 1 |
| `regExpMatchIterator` | 5 | 10 |
| `regExpExecError` | 5 | 10 |
| `regExpExecArguments` | 1 | 2 |
| `regExpExecReuse` | 1 | 2 |
| `typedRABBackward` | 1 | 2 |
| `typedRABRestored` | 2 | 4 |
| `typedRABPrototype` | 1 | 2 |
| `typedRABExhausted` | 2 | 4 |
| `typedRABSpan` | 2 | 4 |
| `typedRABOffset` | 1 | 2 |
| `jumpGroup` | 2 | 4 |
| `blockBindings` | 17 | 34 |
| `blockLeave` | 14 | 28 |
| `blockMissing` | 1 | 2 |
| `blockRedeclare` | 6 | 12 |
| `regExpUnicodeLoop` | 3 | 6 |
| `regExpLegacyMatch` | 6 | 12 |
| `regExpLegacyParts` | 4 | 8 |
| `regExpThrow` | 5 | 10 |
| `regExpMatchReject` | 3 | 6 |
| `iteratorSearch` | 5 | 10 |
| `typedRABWindow` | 2 | 4 |
| `typedRABLength` | 7 | 14 |
| `typedRABTracking` | 3 | 6 |
| `typedRABProbe` | 5 | 10 |
| `typedRABProbeDirect` | 2 | 4 |
| `typedRABProbeHelpers` | 2 | 4 |
| `iteratorFloat` | 2 | 4 |
| `typedRABFloat` | 3 | 6 |
| `typedSortResize` | 2 | 4 |
| `typedRABViews` | 3 | 6 |
| `iteratorStable` | 6 | 12 |
| `iteratorStableArray` | 5 | 10 |
| `typedRABStable` | 6 | 12 |
| `typedRABStableArray` | 3 | 6 |
| `typedRABResult` | 2 | 4 |
| `iteratorAt` | 2 | 4 |
| `typedRABAt` | 2 | 4 |
| `iteratorLocate` | 4 | 8 |
| `typedRABLocate` | 4 | 8 |
| `regExpUnicodeMatch` | 4 | 8 |
| `stringIndexLoop` | 6 | 12 |
| `stringCharLoop` | 3 | 6 |
| `regExpUnicodeExec` | 3 | 6 |
| `regExpUnicodeRows` | 4 | 8 |
| `jumpSum` | 2 | 4 |
| `jumpEval` | 2 | 4 |
| `jumpLet` | 7 | 14 |
| `jumpBlock` | 4 | 8 |
| `errorCause` | 3 | 6 |
| `errorCauseNative` | 2 | 4 |
| `errorSequence` | 3 | 6 |
| `errorSequenceArray` | 1 | 2 |
| `errorReceiverBag` | 1 | 2 |
| `errorCreateCopy` | 2 | 4 |
| `aggregateFields` | 2 | 4 |
| `aggregateFieldsProperty` | 4 | 8 |
| `aggregateTarget` | 3 | 6 |
| `aggregateTargetEval` | 1 | 2 |
| `aggregateIter` | 1 | 2 |
| `aggregateIterArray` | 1 | 2 |
| `aggregateIterOrder` | 1 | 2 |
| `stringRawTag` | 4 | 8 |
| `stringCast` | 6 | 12 |
| `stringCallback` | 3 | 6 |
| `stringLocaleUnicode` | 6 | 12 |
| `stringCaseChecks` | 4 | 8 |
| `stringLocaleFields` | 6 | 12 |
| `stringCaseProjection` | 2 | 4 |
| `stringCaseFallback` | 4 | 8 |
| `stringLocaleFallback` | 4 | 8 |
| `tryCompletion` | 1 | 2 |
| `tryInteger` | 1 | 2 |
| `jumpCatch` | 4 | 8 |
| `jumpLine` | 2 | 4 |
| `tryErrors` | 2 | 4 |
| `errorRender` | 11 | 22 |
| `errorAbrupt` | 9 | 18 |
| `errorIntegrity` | 1 | 2 |
| `errorIdentity` | 8 | 16 |
| `errorIdentityConstructor` | 1 | 2 |
| `errorIdentityCross` | 1 | 2 |
| `errorIdentityDynamic` | 1 | 2 |
| `errorPrototype` | 6 | 12 |
| `errorPrototypeProperty` | 2 | 4 |
| `regExpRecompile` | 7 | 14 |
| `regExpCompileAlias` | 4 | 8 |
| `regExpCompileGuard` | 3 | 6 |
| `regExpCompileCoercion` | 2 | 4 |
| `iteratorCells` | 7 | 14 |
| `iteratorCellsArray` | 1 | 2 |
| `iteratorMutate` | 6 | 12 |
| `htmlDDAFrom` | 1 | 2 |
| `htmlDDATypedFrom` | 1 | 2 |
| `tryDelete` | 1 | 1 |
| `tryWith` | 1 | 1 |
| `errorFamily` | 47 | 94 |
| `errorFamilyProperty` | 35 | 70 |
| `errorFamilyConstructor` | 7 | 14 |
| `regExpDot` | 4 | 8 |
| `regExpPoint` | 3 | 6 |
| `regExpCell` | 3 | 6 |
| `regExpCodePoint` | 6 | 12 |
| `regExpSetAlias` | 3 | 6 |
| `regExpLink` | 2 | 4 |
| `iteratorCopy` | 12 | 24 |
| `typedSortStable` | 1 | 2 |
| `iteratorMap` | 6 | 12 |
| `iteratorMapStrict` | 2 | 2 |
| `iteratorMapSloppy` | 2 | 2 |
| `iteratorBuild` | 4 | 8 |
| `iteratorBuildProperties` | 2 | 4 |
| `tryBindings` | 4 | 8 |
| `tryScope` | 5 | 10 |
| `tryScopeEval` | 1 | 1 |
| `parameterScope` | 40 | 80 |
| `regExpStatement` | 8 | 16 |
| `regExpTemplate` | 7 | 14 |
| `trySwitch` | 2 | 4 |
| `switchMatch` | 5 | 10 |
| `switchScope` | 5 | 10 |
| `switchScopeEval` | 2 | 2 |
| `typedSort` | 3 | 6 |
| `typedSortExplicit` | 2 | 4 |
| `typedSortValues` | 2 | 4 |
| `typedReverse` | 2 | 4 |
| `typedReverseViews` | 2 | 4 |
| `typedReverseLength` | 2 | 4 |
| `typedSortLength` | 2 | 4 |
| `typedReverseProps` | 2 | 4 |
| `typedSortPrimitive` | 2 | 4 |
| `typedSortGate` | 4 | 8 |
| `forOfUsingDraft` | 2 | 4 |
| `asyncForOfUsingDraft` | 1 | 2 |
| `moduleAsyncForOfUsingDraft` | 1 | 1 |
| `ifChoice` | 16 | 32 |
| `ifChoiceEval` | 1 | 2 |
| `tryLoop` | 24 | 48 |
| `tryFinally` | 3 | 6 |
| `tryFunction` | 3 | 6 |
| `tryForIn` | 4 | 8 |
| `tryCatch` | 7 | 14 |
| `tryReceiver` | 4 | 4 |
| `regExpEscape` | 8 | 16 |
| `regExpEscapeParts` | 2 | 4 |
| `regExpEscapeType` | 1 | 2 |
| `regExpEscapeLoop` | 3 | 6 |
| `regExpUnicodeError` | 8 | 16 |
| `stringPair` | 8 | 16 |
| `typedRelative` | 8 | 16 |
| `typedChange` | 3 | 6 |
| `typedChangePreserves` | 3 | 6 |
| `typedChangeKind` | 3 | 6 |
| `typedChangeLength` | 3 | 6 |
| `typedChangeInvalid` | 2 | 4 |
| `typedChangeBorrow` | 1 | 2 |
| `forOfLive` | 14 | 28 |
| `forOfArguments` | 6 | 6 |
| `forOfArray` | 5 | 10 |
| `forOfAssign` | 7 | 14 |
| `forOfResize` | 5 | 10 |
| `stringSplitProbe` | 9 | 18 |
| `regExpKind` | 8 | 16 |
| `regExpBirth` | 9 | 18 |
| `regExpHierarchy` | 8 | 16 |
| `typedTransform` | 12 | 24 |
| `typedFilterOrder` | 4 | 8 |
| `typedTransformCompare` | 4 | 8 |
| `typedFilterDetach` | 2 | 4 |
| `typedFilterDraftDetach` | 1 | 2 |
| `typedFilterDraftShrink` | 1 | 2 |
| `typedWithValues` | 3 | 6 |
| `typedWithCalls` | 3 | 6 |
| `typedWithEdit` | 2 | 4 |
| `typedWithResize` | 1 | 2 |
| `typedWithExtend` | 1 | 2 |
| `typedWithShrink` | 2 | 4 |
| `typedWithDraftShrink` | 2 | 4 |
| `forOfValues` | 6 | 12 |
| `forOfAbrupt` | 23 | 46 |
| `forOfClose` | 17 | 34 |
| `forOfSuspend` | 8 | 16 |
| `forOfTyped` | 18 | 36 |
| `forOfResult` | 8 | 16 |
| `stringHook` | 9 | 18 |
| `stringMutation` | 7 | 14 |
| `stringSurface` | 8 | 16 |
| `stringSurfaceHelper` | 5 | 10 |
| `stringExotic` | 12 | 24 |
| `stringExoticPower` | 2 | 4 |
| `stringExoticProperties` | 1 | 2 |
| `stringAnnexSubstr` | 10 | 20 |
| `iteratorAttempt` | 11 | 22 |
| `typedAttempt` | 11 | 22 |
| `typedAnswer` | 22 | 44 |
| `typedAnswerAny` | 4 | 8 |
| `typedAnswerBool` | 8 | 16 |
| `classicForCount` | 3 | 6 |
| `classicForContinue` | 2 | 4 |
| `classicForLet` | 5 | 5 |
| `forOfScope` | 13 | 26 |
| `forOfScopeSloppy` | 3 | 3 |
| `forOfScopeEval` | 1 | 1 |
| `regExpSplitSpecies` | 5 | 10 |
| `stringFlags` | 4 | 8 |
| `stringPoison` | 7 | 14 |
| `iteratorResizeCallback` | 22 | 44 |
| `typedRABCallback` | 22 | 44 |
| `classicForEmpty` | 2 | 4 |
| `classicForCells` | 4 | 8 |
| `classicForCellsEval` | 2 | 2 |
| `classicForInEval` | 1 | 2 |
| `classicForEval` | 2 | 4 |
| `regExpCallback` | 4 | 8 |
| `regExpAttributes` | 9 | 18 |
| `regExpReplaceState` | 10 | 20 |
| `regExpMatchError` | 9 | 18 |
| `typedFreeze` | 1 | 2 |
| `typedDefineSeries` | 2 | 4 |
| `typedViewLength` | 12 | 24 |
| `iteratorResize` | 6 | 12 |
| `typedRABIterator` | 6 | 12 |
| `classicFor` | 21 | 42 |
| `lexicalUpdate` | 3 | 6 |
| `classicForLabel` | 8 | 16 |
| `classicForTrap` | 6 | 12 |
| `classicForDeep` | 2 | 4 |
| `classicForDeepSloppy` | 2 | 2 |
| `classicForUpdate` | 5 | 10 |
| `regExpItems` | 7 | 14 |
| `regExpCharacterClasses` | 12 | 24 |
| `regExpDelimiter` | 11 | 22 |
| `typedDefineOrdinary` | 6 | 12 |
| `typedDefineNumeric` | 2 | 4 |
| `typedDefineClosed` | 4 | 8 |
| `typedDefineResize` | 2 | 4 |
| `withScope` | 106 | 106 |
| `withScopeTail` | 2 | 2 |
| `lexicalCapture` | 3 | 6 |
| `lexicalDynamic` | 7 | 14 |
| `lexicalDynamicStrict` | 2 | 2 |
| `lexicalDirectSloppy` | 1 | 1 |
| `lexicalNamesSloppy` | 3 | 3 |
| `lexicalFor` | 5 | 10 |
| `regExpSplitDynamic` | 13 | 26 |
| `arrayHas` | 2 | 4 |
| `typedOwnDetach` | 2 | 4 |
| `typedOwnInfinity` | 2 | 2 |
| `evalLexical` | 12 | 24 |
| `lexicalInit` | 17 | 34 |
| `lexicalSwitch` | 6 | 12 |
| `evalDefaultSloppy` | 11 | 11 |
| `asyncEvalDefaultSloppy` | 5 | 5 |
| `lexicalShadow` | 4 | 8 |
| `regExpDirectional` | 14 | 28 |
| `regExpDirectionalVar` | 2 | 4 |
| `regExpParts` | 11 | 22 |
| `typedIterCore` | 10 | 20 |
| `typedIterPair` | 2 | 4 |
| `typedGetter` | 15 | 30 |
| `typedOwnKeys` | 8 | 16 |
| `typedOwnResize` | 4 | 8 |
| `typedHas` | 4 | 8 |
| `evalGlobal` | 5 | 10 |
| `evalGlobalMulti` | 1 | 2 |
| `evalGlobalSloppy` | 5 | 5 |
| `evalGlobalMultiSloppy` | 1 | 1 |
| `evalCellsSloppy` | 6 | 6 |
| `evalVisibility` | 6 | 12 |
| `evalVisibilitySloppy` | 2 | 2 |
| `evalVisibilityStrict` | 5 | 5 |
| `evalMeta` | 16 | 32 |
| `stringPatternObject` | 10 | 20 |
| `stringReplace` | 8 | 16 |
| `stringPatternBorrow` | 7 | 14 |
| `stringPatternPair` | 5 | 10 |
| `stringPatternDirect` | 6 | 12 |
| `stringPatternOrder` | 4 | 8 |
| `typedInternal` | 4 | 8 |
| `typedLocale` | 14 | 28 |
| `typedLocaleFormat` | 4 | 8 |
| `typedLocaleTag` | 4 | 8 |
| `typedLocaleCapture` | 2 | 4 |
| `arrayLocaleArgs` | 1 | 2 |
| `objectLocale` | 7 | 14 |
| `objectLocaleHelper` | 1 | 2 |
| `objectLocaleStrict` | 2 | 2 |
| `evalSyntax` | 11 | 22 |
| `evalStrictness` | 4 | 8 |
| `evalStrictnessSloppy` | 3 | 3 |
| `evalStrictnessStrict` | 7 | 7 |
| `evalScopes` | 13 | 26 |
| `evalScopesSloppy` | 4 | 4 |
| `evalScopesStrict` | 1 | 1 |
| `evalPreflight` | 9 | 18 |
| `evalPreflightSloppy` | 4 | 4 |
| `evalPreflightStrict` | 2 | 2 |
| `annexNested` | 0 | 0 |
| `stringPatternSearch` | 11 | 22 |
| `stringPatternMatch` | 7 | 14 |
| `stringPatternCursor` | 9 | 18 |
| `stringPatternTemplate` | 14 | 28 |
| `stringPatternCallback` | 4 | 8 |
| `typedWindowAliasValues` | 4 | 8 |
| `typedJoin` | 10 | 20 |
| `typedJoinDetach` | 2 | 4 |
| `typedJoinGrowth` | 2 | 4 |
| `typedJoinOnce` | 1 | 2 |
| `typedWindowDiff` | 4 | 8 |
| `typedSliceDetach` | 12 | 24 |
| `typedSubDetach` | 1 | 2 |
| `typedSliceAlias` | 1 | 2 |
| `typedSliceCast` | 2 | 4 |
| `annexLocal` | 4 | 4 |
| `annexCollision` | 1 | 1 |
| `annexRealm` | 1 | 2 |
| `evalErrors` | 31 | 32 |
| `evalResult` | 25 | 50 |
| `regExpCustom` | 12 | 24 |
| `regExpNamed` | 15 | 30 |
| `stringExpression` | 12 | 24 |
| `stringAbrupt` | 12 | 24 |
| `stringConcat` | 11 | 22 |
| `stringBorrowed` | 3 | 6 |
| `stringConcatEffect` | 2 | 4 |
| `stringGetter` | 12 | 24 |
| `typedRange` | 28 | 56 |
| `typedRangeGate` | 24 | 48 |
| `typedRangeFill` | 10 | 20 |
| `typedRangeDetach` | 6 | 12 |
| `typedRangeReturn` | 10 | 20 |
| `typedWindow` | 16 | 32 |
| `typedWindowGate` | 16 | 32 |
| `typedWindowSizes` | 8 | 16 |
| `typedWindowAlias` | 4 | 8 |
| `annexScript` | 88 | 88 |
| `annexGlobal` | 16 | 16 |
| `annexProperty` | 48 | 48 |
| `annexParameter` | 40 | 40 |
| `annexClosure` | 24 | 24 |
| `annexOverwrite` | 16 | 16 |
| `annexCapture` | 16 | 16 |
| `stringRegExp` | 6 | 12 |
| `regExpSubstitution` | 16 | 32 |
| `regExpResult` | 17 | 34 |
| `regExpQuery` | 6 | 12 |
| `regExpMatches` | 6 | 12 |
| `typedSetResize` | 4 | 8 |
| `typedSetCastResize` | 1 | 2 |
| `typedSetRetry` | 2 | 4 |
| `typedSetSameResize` | 1 | 2 |
| `annexEval` | 168 | 168 |
| `annexConflict` | 144 | 144 |
| `annexBarrier` | 112 | 112 |
| `annexBinding` | 64 | 64 |
| `stringRaw` | 19 | 38 |
| `stringRawGetter` | 3 | 6 |
| `stringRawAssign` | 1 | 2 |
| `stringCodes` | 10 | 20 |
| `stringCodeUnits` | 6 | 12 |
| `stringCodeZero` | 1 | 2 |
| `stringCodeAlias` | 3 | 6 |
| `stringCodeHooks` | 1 | 2 |
| `stringCodeGetter` | 1 | 2 |
| `typedSetSlots` | 10 | 20 |
| `typedSetPrimitive` | 2 | 4 |
| `typedSetBigInt` | 7 | 14 |
| `typedSetWidth` | 2 | 4 |
| `typedSetContent` | 3 | 6 |
| `typedSetOffset` | 6 | 12 |
| `typedSetCoerce` | 2 | 4 |
| `dataViewAccess` | 10 | 20 |
| `dataViewAccessProperties` | 11 | 22 |
| `dataViewConversion` | 10 | 20 |
| `dataViewPrimitive` | 2 | 4 |
| `dataViewHelpers` | 1 | 2 |
| `dataViewHelpersProperty` | 2 | 4 |
| `dataViewHelpersDetach` | 1 | 2 |
| `bufferMeta` | 1 | 2 |
| `bufferMetaProperties` | 2 | 4 |
| `stringCaseLegacy` | 16 | 32 |
| `stringLocaleLegacy` | 16 | 32 |
| `stringCase` | 6 | 12 |
| `stringGuard` | 15 | 30 |
| `stringEntrance` | 9 | 18 |
| `stringCreation` | 17 | 34 |
| `typedSetEffects` | 10 | 20 |
| `typedSetLate` | 1 | 2 |
| `typedSetPayload` | 1 | 2 |
| `typedSetTables` | 12 | 24 |
| `keyedValid` | 2 | 4 |
| `keyedValidNaN` | 2 | 4 |
| `keyedExtras` | 3 | 6 |
| `keyedExtrasArray` | 1 | 2 |
| `keyedExtrasDynamic` | 2 | 4 |
| `regExpCoercion` | 10 | 20 |
| `regExpBuilt` | 16 | 32 |
| `regExpIdentity` | 10 | 20 |
| `regExpCopy` | 5 | 10 |
| `typedFromDetach` | 3 | 6 |
| `typedFromShrink` | 3 | 6 |
| `typedOfEdit` | 1 | 2 |
| `typedFromTruncate` | 1 | 2 |
| `typedSetGate` | 22 | 44 |
| `typedSetDetach` | 8 | 16 |
| `keyedEffects` | 2 | 4 |
| `keyedEffectsArray` | 14 | 28 |
| `keyedGroup` | 18 | 36 |
| `keyedGroupArray` | 10 | 20 |
| `keyedGroupStrict` | 2 | 2 |
| `regExpFold` | 15 | 30 |
| `regExpLine` | 17 | 34 |
| `stringSplitOrder` | 6 | 12 |
| `typedStaticCustom` | 8 | 16 |
| `typedStaticAbrupt` | 4 | 8 |
| `typedInput` | 10 | 20 |
| `typedInputCells` | 6 | 12 |
| `typedInputHooks` | 10 | 20 |
| `typedInputBig` | 7 | 14 |
| `typedInputWidth` | 2 | 4 |
| `keyedConstructor` | 22 | 44 |
| `keyedAdder` | 21 | 42 |
| `keyedAdderArray` | 2 | 4 |
| `keyedLike` | 11 | 22 |
| `keyedLikeArray` | 16 | 32 |
| `stringUnits` | 20 | 40 |
| `regExpCompare` | 18 | 36 |
| `regExpBorrow` | 20 | 40 |
| `regExpGuard` | 14 | 28 |
| `typedStaticValues` | 30 | 60 |
| `typedStaticMap` | 4 | 8 |
| `typedStaticMapStrict` | 2 | 2 |
| `typedStaticMapSloppy` | 2 | 2 |
| `keyedEach` | 27 | 54 |
| `keyedEachSloppy` | 2 | 2 |
| `keyedEachStrict` | 2 | 2 |
| `keyedIterator` | 16 | 32 |
| `keyedResume` | 16 | 32 |
| `keyedResumeMetadata` | 6 | 12 |
| `regexpFlags` | 13 | 26 |
| `regexpFlagRealm` | 8 | 16 |
| `stringBuild` | 28 | 56 |
| `typedCtorBacked` | 2 | 4 |
| `typedCtorSubclass` | 1 | 2 |
| `typedStaticGate` | 37 | 74 |
| `keyedInsert` | 19 | 38 |
| `keyedInsertProperties` | 8 | 16 |
| `keyedInsertConstructors` | 4 | 8 |
| `keyedShape` | 8 | 16 |
| `keyedShapeProperties` | 12 | 24 |
| `keyedShapeConstructors` | 6 | 12 |
| `regexpFlagAccess` | 30 | 60 |
| `regexpFlagDescriptor` | 11 | 22 |
| `regexpFlagProperty` | 22 | 44 |
| `regexpFlagWrite` | 3 | 6 |
| `typedCtorObject` | 5 | 10 |
| `typedCtorPop` | 1 | 2 |
| `keyedCombine` | 18 | 36 |
| `keyedCombineArray` | 41 | 82 |
| `keyedRequest` | 33 | 66 |
| `keyedRequestStrict` | 2 | 2 |
| `stringCalls` | 91 | 182 |
| `regExpLiteral` | 21 | 42 |
| `regExpCursor` | 10 | 20 |
| `typedCtorCopy` | 13 | 26 |
| `typedCtorIndex` | 10 | 20 |
| `keyedRecord` | 56 | 112 |
| `typedCtorNew` | 36 | 72 |
| `typedCtorProto` | 34 | 68 |
| `typedCtorRealm` | 12 | 24 |
| `stringSearch` | 67 | 134 |
| `stringSearchUnits` | 1 | 2 |
| `stringPosition` | 33 | 66 |
| `stringSplit` | 74 | 148 |
| `stringForm` | 129 | 258 |
| `keyedBrand` | 187 | 374 |
| `keyedTable` | 104 | 208 |
| `typedArrayBigConversion` | 3 | 6 |
| `typedArrayConversion` | 8 | 16 |
| `regExpModifier` | 52 | 104 |
| `regExpModifierParts` | 1 | 2 |
| `typedArrayConstructor` | 33 | 66 |
| `typedArrayConcrete` | 22 | 44 |
| `typedArrayConcreteProperty` | 38 | 76 |
| `typedArrayConcreteConstructor` | 11 | 22 |
| `bufferView` | 8 | 16 |
| `bufferViewTyped` | 5 | 10 |
| `bufferResize` | 7 | 14 |
| `bufferUnbound` | 3 | 6 |
| `regExpContext` | 81 | 162 |
| `regExpModeError` | 77 | 154 |
| `regExpInvalid` | 65 | 130 |
| `bufferSlice` | 33 | 66 |
| `bufferMove` | 24 | 48 |
| `regExpArray` | 138 | 276 |
| `typedSpeciesRegionArgs` | 0 | 0 |
| `typedSpeciesCount` | 12 | 24 |
| `typedSpeciesIdentity` | 16 | 32 |
| `bufferAttempt` | 28 | 56 |
| `bufferAttemptDetach` | 4 | 8 |
| `bufferSpecies` | 22 | 44 |
| `isArrayScript` | 26 | 52 |
| `typedSpeciesResize` | 6 | 12 |
| `typedSpeciesDestination` | 6 | 12 |
| `bufferBuild` | 30 | 60 |
| `bufferIndex` | 2 | 4 |
| `bufferTarget` | 8 | 16 |
| `bufferTargetEmpty` | 2 | 4 |
| `dataViewConstruct` | 11 | 22 |
| `dataViewConstructDetach` | 1 | 2 |
| `dataViewResize` | 22 | 44 |
| `typedSpeciesDefault` | 24 | 48 |
| `typedSpeciesInherited` | 8 | 16 |
| `arrayShadow` | 25 | 50 |
| `arrayConcat` | 26 | 52 |
| `arrayConcatCompare` | 7 | 14 |
| `dataViewDirect` | 42 | 84 |
| `typedSpeciesGate` | 46 | 92 |
| `arraySort` | 27 | 54 |
| `arraySortCompare` | 10 | 20 |
| `typedArrayIndexRealm` | 12 | 24 |
| `bufferSlots` | 44 | 88 |
| `bufferSlotsDetach` | 5 | 10 |
| `arraySpecies` | 27 | 54 |
| `arraySpeciesRealm` | 4 | 8 |
| `typedArrayUpdateDetach` | 10 | 20 |
| `typedArrayDelete` | 1 | 2 |
| `typedArrayDeleteDetach` | 5 | 10 |
| `typedArrayDeleteStrict` | 12 | 12 |
| `typedArrayDeleteSloppy` | 12 | 12 |
| `typedArrayResize` | 50 | 100 |
| `arraySpeciesEdit` | 28 | 56 |
| `arraySpeciesEditRealm` | 6 | 12 |
| `typedArrayIndex` | 28 | 56 |
| `typedArrayIndexDetach` | 8 | 16 |
| `typedArrayUpdate` | 47 | 94 |
| `typedArrayDetach` | 62 | 124 |
| `typedCallbackGate` | 22 | 44 |
| `typedCallbackCount` | 4 | 8 |
| `typedSearch` | 63 | 126 |
| `typedSearchDetach` | 12 | 24 |
| `typedCallbackChange` | 28 | 56 |
| `typedCallbackDetach` | 12 | 24 |
| `typedCallbackPredicate` | 8 | 16 |
| `typedSearchNaN` | 3 | 6 |
| `arrayForward` | 40 | 80 |
| `typedCallback` | 112 | 224 |
| `typedCallbackThisSloppy` | 8 | 8 |
| `typedCallbackThisStrict` | 8 | 8 |
| `typedArrayOrdinary` | 32 | 64 |
| `typedArrayOrdinaryDetach` | 19 | 38 |
| `typedCallbackExtra` | 22 | 44 |
| `typedCallbackLength` | 18 | 36 |
| `arrayRange` | 37 | 74 |
| `arrayRangeCompare` | 50 | 100 |
| `arrayScript` | 64 | 128 |
| `typedCtorBuffer` | 68 | 136 |
| `typedCtorDetach` | 6 | 12 |
| `arrayCallbackFrames` | 229 | 458 |
| `inheritedCallback` | 72 | 144 |
| `typedArrayInheritance` | 86 | 172 |
| `propertyEscapes` | 362 | 724 |
| `typedArrayProperty` | 119 | 238 |
| `typedArrayPropertyReverse` | 3 | 6 |
| `arrayEdit` | 132 | 264 |
| `dataViewShared` | 9 | 18 |
| `dataViewBrand` | 48 | 96 |
| `typedArrayBrand` | 133 | 266 |
| `asyncIteratorTwin` | 1 | 2 |
| `asyncIteratorNames` | 1 | 2 |
| `asyncIteratorProxy` | 1 | 2 |
| `searchEffects` | 149 | 298 |
| `dataViewRange` | 140 | 280 |
| `dataViewDetach` | 74 | 148 |
| `dataViewBytes` | 90 | 180 |
| `asyncIteratorThis` | 1 | 2 |
| `asyncIteratorThisSloppy` | 2 | 2 |
| `asyncIteratorThisStrict` | 2 | 2 |
| `chainFlow` | 5 | 10 |
| `arraySearch` | 212 | 424 |
| `asyncIteratorIsolation` | 2 | 4 |
| `asyncIteratorMap` | 6 | 12 |
| `asyncIteratorMapCounter` | 2 | 4 |
| `asyncIteratorMapValues` | 2 | 4 |
| `asyncIteratorConstruct` | 7 | 14 |
| `asyncIteratorConstructValues` | 2 | 4 |
| `symbolMethod` | 16 | 32 |
| `asyncIteratorThenable` | 13 | 26 |
| `asyncIteratorThenableValues` | 2 | 4 |
| `asyncIteratorFinally` | 1 | 2 |
| `asyncIteratorCopy` | 14 | 28 |
| `asyncIteratorCopyValues` | 4 | 8 |
| `asyncIteratorObserve` | 8 | 16 |
| `temporalWrong` | 31 | 62 |
| `proxyWith` | 17 | 17 |
| `proxyWithLog` | 2 | 2 |
| `proxyWithProperty` | 1 | 1 |
| `symbolRealm` | 13 | 26 |
| `symbolRegistry` | 9 | 18 |
| `symbolRegistryRealm` | 2 | 4 |
| `asyncIteratorReject` | 11 | 22 |
| `asyncIteratorClose` | 10 | 20 |
| `asyncIteratorWait` | 1 | 2 |
| `temporalNumeric` | 26 | 52 |
| `proxyCall` | 17 | 34 |
| `proxyCallHelper` | 5 | 10 |
| `asyncFromSync` | 20 | 40 |
| `syncAdapterPromise` | 1 | 2 |
| `temporalParameters` | 31 | 62 |
| `argumentEscape` | 2 | 4 |
| `reflectData` | 18 | 36 |
| `reflectDataHelper` | 1 | 2 |
| `reflectDataCompare` | 3 | 6 |
| `moduleAwait` | 204 | 204 |
| `moduleAsyncKeys` | 9 | 9 |
| `temporalIncrement` | 34 | 68 |
| `argumentProbes` | 18 | 27 |
| `argumentProbesProperties` | 1 | 2 |
| `argumentContexts` | 4 | 4 |
| `argumentContextsProperties` | 3 | 5 |
| `moduleAsyncTicks` | 2 | 2 |
| `moduleAsyncLoop` | 1 | 1 |
| `moduleAsyncTree` | 6 | 6 |
| `temporalZoneBag` | 30 | 60 |
| `argumentMap` | 38 | 46 |
| `argumentMapProperties` | 86 | 145 |
| `argumentDefaults` | 28 | 56 |
| `moduleAsync` | 13 | 13 |
| `temporalTransfer` | 37 | 74 |
| `defaults` | 117 | 234 |
| `objectDefaults` | 18 | 36 |
| `asyncThenable` | 26 | 52 |
| `asyncThenableHelper` | 2 | 4 |
| `temporalZone` | 22 | 44 |
| `boxedMethod` | 26 | 52 |
| `generatorControl` | 33 | 66 |
| `asyncEvalParams` | 16 | 16 |
| `generatorEvalParams` | 16 | 16 |
| `temporalFuture` | 22 | 44 |
| `proxyPrototype` | 28 | 56 |
| `reflectAbrupt` | 31 | 62 |
| `promiseTail` | 1 | 2 |
| `temporalCalendarInput` | 43 | 86 |
| `objectLiteralProperties` | 3 | 6 |
| `objectLiteral` | 36 | 72 |
| `proxyCreate` | 33 | 66 |
| `proxyCreateConstructor` | 2 | 4 |
| `proxyCreateProperty` | 2 | 4 |
| `promiseBirth` | 7 | 12 |
| `promiseFollow` | 4 | 8 |
| `promiseIdentity` | 2 | 4 |
| `temporalMonth` | 44 | 88 |
| `objectTag` | 37 | 74 |
| `promiseLift` | 24 | 48 |
| `promiseLiftConstructor` | 1 | 2 |
| `promiseSurface` | 12 | 24 |
| `promiseSurfaceHelper` | 8 | 16 |
| `promiseSurfaceConstructor` | 1 | 2 |
| `temporalSubclass` | 45 | 90 |
| `objectCreateTail` | 1 | 2 |
| `objectCreateHelper` | 1 | 2 |
| `proxyEffects` | 55 | 108 |
| `asyncPromiseCapability` | 9 | 18 |
| `asyncPromiseFinally` | 5 | 10 |
| `asyncPromiseFinallyConstructor` | 4 | 8 |
| `asyncPromisePrototype` | 6 | 12 |
| `temporalDurationString` | 10 | 20 |
| `temporalDurationStringHelper` | 16 | 32 |
| `temporalDurationOperand` | 4 | 8 |
| `temporalDurationOperandHelper` | 12 | 24 |
| `objectCreate` | 66 | 132 |
| `objectLineage` | 57 | 114 |
| `promiseFlow` | 27 | 54 |
| `asyncPromiseInvoke` | 30 | 60 |
| `asyncPromiseResolve` | 19 | 38 |
| `asyncPromiseResolveHelper` | 4 | 8 |
| `asyncPromiseReaction` | 9 | 14 |
| `asyncPromiseReactionHelper` | 4 | 8 |
| `temporalShiftSeries` | 36 | 72 |
| `classAccessorKeys` | 10 | 20 |
| `superPoison` | 4 | 8 |
| `proxyOrigin` | 65 | 130 |
| `proxyOriginRealm` | 32 | 64 |
| `objectBox` | 69 | 138 |
| `asyncPromiseInputs` | 21 | 42 |
| `asyncPromiseInputsHelper` | 5 | 10 |
| `asyncPromiseMixed` | 4 | 8 |
| `asyncPromiseMixedHelper` | 1 | 2 |
| `asyncPromiseDispatch` | 18 | 36 |
| `temporalSpanSeries` | 48 | 96 |
| `classFieldKeys` | 4 | 8 |
| `classFieldKeysLog` | 4 | 8 |
| `classFieldValue` | 14 | 28 |
| `classSpecial` | 8 | 16 |
| `classSpecialProperties` | 4 | 8 |
| `classShape` | 12 | 24 |
| `superKey` | 4 | 8 |
| `superUnbound` | 4 | 8 |
| `temporalStringOption` | 82 | 164 |
| `temporalDurationReject` | 60 | 120 |
| `temporalRecord` | 40 | 80 |
| `temporalRecordHelper` | 48 | 96 |
| `promiseCallable` | 27 | 54 |
| `promiseCallableConstructor` | 1 | 2 |
| `promiseCallableProperty` | 14 | 28 |
| `promiseBarrier` | 19 | 38 |
| `promiseBarrierHelper` | 9 | 18 |
| `promiseExecutor` | 18 | 36 |
| `promiseTry` | 5 | 10 |
| `promiseStatic` | 37 | 74 |
| `asyncPromiseTry` | 3 | 6 |
| `asyncPromiseOrder` | 20 | 40 |
| `asyncPromiseTryArgs` | 1 | 2 |
| `asyncPromiseOrderCompare` | 2 | 4 |
| `asyncGeneratorConstruct` | 6 | 12 |
| `asyncGeneratorReentry` | 5 | 10 |
| `generatorSyncPromise` | 2 | 4 |
| `asyncGeneratorGetter` | 3 | 6 |
| `classDefault` | 11 | 22 |
| `classExtends` | 13 | 26 |
| `classOverride` | 5 | 10 |
| `classStatic` | 9 | 18 |
| `classSchedule` | 4 | 8 |
| `classAsi` | 8 | 16 |
| `classStaticOrder` | 2 | 4 |
| `classScheduleProperties` | 10 | 20 |
| `temporalDay` | 84 | 168 |
| `temporalMerge` | 60 | 120 |
| `temporalChain` | 52 | 104 |
| `temporalStringPrecision` | 83 | 166 |
| `asyncSpace` | 49 | 98 |
| `asyncSpaceSloppy` | 8 | 8 |
| `asyncSpaceStrict` | 8 | 8 |
| `moduleAsyncSpace` | 2 | 2 |
| `moduleDeferred` | 67 | 67 |
| `moduleDeferredPrivate` | 1 | 1 |
| `moduleDeferredAsync` | 4 | 4 |
| `moduleDeferredOrder` | 3 | 3 |
| `moduleDeferredSyntax` | 2 | 2 |
| `yieldSpread` | 24 | 48 |
| `yieldSpreadCompare` | 12 | 24 |
| `temporalPairDate` | 20 | 40 |
| `temporalPairTime` | 20 | 40 |
| `temporalPairMonth` | 20 | 40 |
| `temporalPairZoned` | 20 | 40 |
| `asyncGeneratorRequests` | 3 | 6 |
| `asyncGeneratorAwaitRequests` | 1 | 2 |
| `asyncGeneratorBrand` | 6 | 12 |
| `asyncGeneratorQueue` | 17 | 34 |
| `asyncSpread` | 24 | 48 |
| `asyncSpreadCompare` | 12 | 24 |
| `superErrors` | 14 | 28 |
| `superErrorsSloppy` | 2 | 2 |
| `superErrorsStrict` | 2 | 2 |
| `superCalls` | 7 | 14 |
| `superCallsRealm` | 1 | 2 |
| `classSuper` | 8 | 16 |
| `dynamicOptionAbrupt` | 2 | 4 |
| `asyncDynamicOptionFault` | 8 | 16 |
| `asyncDynamicOptionLoad` | 9 | 18 |
| `asyncDynamicOptionLoadSloppy` | 1 | 1 |
| `dynamicOptionOrder` | 1 | 2 |
| `temporalDistance` | 24 | 48 |
| `temporalWrap` | 90 | 180 |
| `superMethod` | 17 | 34 |
| `temporalBoundary` | 96 | 192 |
| `asyncDynamicArgument` | 22 | 44 |
| `asyncDynamicArgumentSloppy` | 2 | 2 |
| `superCopy` | 12 | 24 |
| `superProperty` | 4 | 8 |
| `superCompare` | 1 | 2 |
| `moduleMeta` | 10 | 10 |
| `temporalMatrixDate` | 46 | 92 |
| `temporalMatrixTime` | 46 | 92 |
| `temporalMatrixZoned` | 46 | 92 |
| `temporalMatrixMonth` | 36 | 72 |
| `computedHome` | 3 | 6 |
| `spread` | 72 | 144 |
| `superItems` | 24 | 48 |
| `copy` | 36 | 72 |
| `copyProperty` | 12 | 24 |
| `copyCompare` | 3 | 6 |
| `dynamicLeaf` | 27 | 54 |
| `dynamicLeafSloppy` | 6 | 6 |
| `dynamicSourceObject` | 18 | 36 |
| `dynamicSourceObjectSloppy` | 4 | 4 |
| `moduleLive` | 69 | 69 |
| `moduleNamespace` | 32 | 32 |
| `moduleGlobal` | 19 | 19 |
| `moduleNames` | 10 | 10 |
| `moduleBindings` | 14 | 14 |
| `moduleHashbang` | 1 | 1 |
| `temporalInfinity` | 31 | 62 |
| `classPrivateOrder` | 9 | 18 |
| `computedOrder` | 17 | 34 |
| `computedReserved` | 15 | 30 |
| `computedPower` | 18 | 36 |
| `computedAccess` | 8 | 16 |
| `asyncDynamic` | 80 | 160 |
| `asyncMissing` | 16 | 32 |
| `moduleAsyncDynamic` | 16 | 16 |
| `asyncSourceReject` | 48 | 96 |
| `asyncThen` | 90 | 180 |
| `asyncThenGlobal` | 18 | 36 |
| `moduleAsyncThen` | 12 | 12 |
| `dynamicDormant` | 40 | 80 |
| `dynamicClosure` | 10 | 20 |
| `dynamicSourceDormant` | 16 | 32 |
| `dynamicSourceClosure` | 4 | 8 |
| `dynamicDeferredDormant` | 0 | 0 |
| `dynamicDeferredClosure` | 0 | 0 |
| `asyncSourceText` | 51 | 102 |
| `asyncSourceDynamic` | 4 | 8 |
| `temporalText` | 68 | 136 |
| `temporalTextHelper` | 76 | 152 |
| `temporalOptions` | 75 | 150 |
| `temporalCalendar` | 88 | 176 |
| `classPrivateMembers` | 9 | 18 |
| `classPrivateShared` | 18 | 36 |
| `classPrivateFields` | 9 | 18 |
| `classPrivateBase` | 2 | 4 |
| `asyncForbidden` | 85 | 85 |
| `functionForbidden` | 25 | 25 |
| `generatorMetaProperty` | 23 | 46 |
| `generatorMetaConstructor` | 3 | 6 |
| `generatorMeta` | 42 | 84 |
| `generatorAsyncMeta` | 4 | 8 |
| `generatorAsyncMetaDynamic` | 2 | 4 |
| `generatorAsyncMetaProperty` | 20 | 40 |
| `generatorAsyncMetaDynamicProperty` | 3 | 6 |
| `temporalAccessor` | 87 | 174 |
| `temporalDelta` | 108 | 216 |
| `temporalPrecision` | 8 | 16 |
| `temporalPrecisionCompare` | 1 | 2 |
| `temporalPrecisionHelper` | 111 | 222 |
| `classReturn` | 24 | 48 |
| `classBindings` | 25 | 50 |
| `classPrivateEval` | 20 | 40 |
| `argumentCalls` | 110 | 220 |
| `asyncArgumentCalls` | 60 | 120 |
| `asyncReturned` | 66 | 132 |
| `asyncYieldStar` | 72 | 144 |
| `generatorMethod` | 68 | 127 |
| `intrinsicVerify` | 130 | 260 |
| `intrinsicIntegrity` | 74 | 148 |
| `intrinsicPresence` | 42 | 84 |
| `ownCheck` | 100 | 200 |
| `temporalTypes` | 48 | 96 |
| `classFresh` | 36 | 72 |
| `classFactory` | 28 | 42 |
| `classFactoryRealm` | 10 | 13 |
| `classStampLog` | 3 | 6 |
| `classStamp` | 33 | 66 |
| `computedAbrupt` | 29 | 58 |
| `computedYield` | 9 | 18 |
| `temporalFrom` | 32 | 64 |
| `temporalMoveISO` | 6 | 12 |
| `temporalMoveDate` | 108 | 216 |
| `temporalMoveTime` | 108 | 216 |
| `temporalMoveZoned` | 108 | 216 |
| `temporalMoveMonth` | 74 | 148 |
| `temporalCycle` | 52 | 104 |
| `temporalYear` | 132 | 264 |
| `asyncClassAll` | 120 | 240 |
| `asyncPromiseIter` | 100 | 200 |
| `asyncReject` | 84 | 168 |
| `asyncPromiseMethod` | 48 | 96 |
| `asyncPromiseSequence` | 10 | 20 |
| `intrinsicOwn` | 203 | 406 |
| `temporalGetter` | 99 | 198 |
| `intrinsicType` | 64 | 128 |
| `classElements` | 64 | 128 |
| `classForbidden` | 50 | 50 |
| `classGrammar` | 38 | 76 |
| `classGrammarProperties` | 6 | 12 |
| `temporalInvalid` | 278 | 556 |
| `temporalBuiltin` | 129 | 258 |
| `constructors` | 318 | 636 |
| `annexConstructors` | 16 | 32 |
| `methodConstructors` | 2 | 4 |
| `directConstructors` | 4 | 8 |
| `temporalConstructor` | 123 | 246 |
| `asyncElements` | 288 | 576 |
| `asyncForWrite` | 148 | 267 |
| `asyncForWriteProperties` | 40 | 80 |
| `asyncParams` | 129 | 258 |
| `generatorParamThrow` | 24 | 48 |
| `privateScope` | 95 | 190 |
| `privateGenerator` | 8 | 16 |
| `privateGeneratorProperties` | 44 | 88 |
| `classes` | 172 | 344 |
| `computedDecimal` | 19 | 38 |
| `classEval` | 164 | 320 |
| `temporalProperty` | 397 | 794 |
| `resourceMetadata` | 39 | 78 |
| `editionMetadata` | 25 | 50 |
| `atomicsMetadata` | 3 | 6 |
| `intlProperty` | 150 | 300 |
| `fieldProperties` | 142 | 284 |
| `temporalBrand` | 201 | 402 |
| `classComputed` | 525 | 1,050 |
| `compoundMissing` | 34 | 68 |
| `compoundMissingStrict` | 3 | 3 |
| `classProperties` | 638 | 1,276 |
| `generatorPatternThrow` | 416 | 832 |
| `asyncGen` | 388 | 776 |
| `compound` | 210 | 420 |
| `compoundPrivate` | 67 | 134 |
| `compoundWrite` | 48 | 48 |
| `compoundAccess` | 36 | 72 |
| `binary` | 638 | 1,276 |
| `binarySloppy` | 21 | 21 |
| `valueScripts` | 296 | 592 |
| `binaryEffects` | 19 | 38 |
| `longLiteral` | 2 | 4 |
| `operatorSequence` | 12 | 24 |
| `operatorGroups` | 39 | 78 |
| `asyncDelegate` | 588 | 1,176 |
| `annexMethods` | 56 | 112 |
| `regExpCompileTraits` | 3 | 6 |
| `boundInvocation` | 29 | 58 |
| `boundMetadata` | 5 | 10 |
| `boundMetadataHelper` | 4 | 8 |
| `boundSurface` | 25 | 50 |
| `boundDispatch` | 4 | 8 |
| `boundIntrinsic` | 6 | 12 |
| `boundNewTarget` | 4 | 8 |
| `properties` | 893 | 1,786 |
| `descriptor` | 1,197 | 2,378 |
| `descriptorProperties` | 578 | 1,154 |
| `functionCallVectors` | 1 | 1 |
| `functionApplyVectors` | 1 | 1 |
| `functionMetadata` | 69 | 138 |
| `applyEffects` | 5 | 10 |
| `applyEffectsRest` | 1 | 2 |
| `deleteReference` | 9 | 18 |
| `deleteOrdinary` | 7 | 14 |
| `deleteOrdinarySloppy` | 12 | 12 |
| `deleteOrdinaryStrict` | 2 | 2 |
| `deleteArgs` | 1 | 2 |
| `deleteArgsSloppy` | 3 | 3 |
| `deleteScript` | 13 | 26 |
| `deleteScriptSloppy` | 10 | 10 |
| `deleteFinal` | 1 | 2 |
| `deleteFinalStrict` | 2 | 2 |
| `assignmentVariable` | 13 | 26 |
| `binding` | 4,234 | 8,468 |
| `bindingCompare` | 56 | 112 |
| `bindingProperties` | 168 | 336 |
| `write` | 428 | 761 |
| `writeCompare` | 2 | 4 |
| `writeProperties` | 52 | 102 |
| `writeCompareProperties` | 6 | 12 |
| `asyncBinding` | 1,368 | 2,736 |
| `asyncBindingCompare` | 24 | 48 |
| `asyncBindingProperties` | 72 | 144 |
| `asyncForBinding` | 504 | 1,008 |
| `asyncForBindingProperties` | 36 | 72 |
| `arrayCallback` | 664 | 1,328 |
| `callbackBranch` | 315 | 630 |
| `arrayAccessor` | 60 | 120 |
| `completionDeclarations` | 8 | 16 |
| `completionUsingDraft` | 1 | 2 |
| `completionFlow` | 65 | 130 |
| `completionFlowSloppy` | 2 | 2 |

## Syntax errors before execution

For **4,754 files** (8,859 mode variants), Lean checked both the syntax violation and the [VM halt](../../lean/FlowEarly.lean) on the same input. The evaluation plan cannot issue a request or change state. These files count toward parse rejections only.

| Test262 profile | Files | Mode variants |
| --- | ---: | ---: |
| `blocks` | 310 | 596 |
| `unicodeSets` | 191 | 382 |
| `iterations` | 238 | 388 |
| `functions` | 274 | 475 |
| `control` | 196 | 384 |
| `lexicalErrors` | 50 | 99 |
| `resourceErrors` | 20 | 40 |
| `scopes` | 87 | 142 |
| `rawErrors` | 22 | 22 |
| `moduleErrors` | 205 | 205 |
| `classErrors` | 523 | 1,046 |
| `imports` | 335 | 639 |
| `regexp` | 193 | 386 |
| `bindings` | 1,326 | 2,599 |
| `strings` | 53 | 91 |
| `numerics` | 95 | 180 |
| `names` | 273 | 504 |
| `parse` | 23 | 40 |
| `assignment` | 340 | 641 |

## Promise queue semantics

These [additional proofs](../../test262/README.md#promise-queue-semantics) share their sources with the conformance totals. The first two obligations apply to the same files. The third checks a throwing getter during generator return.

| Proof obligation | Files | Mode variants |
| --- | ---: | ---: |
| Native queue and rejection tracking | 111 | 214 |
| Independent callback rules | 111 | 214 |
| Async generator return and a throwing constructor getter | 3 | 6 |

Separate [diagnostics](differences.md#separate-diagnostics) with verified callback rules and a residual rejection remain pending (1 file). [Scope of the reference interpreter](../../test262/README.md#promise-queue-semantics).

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 49,268 | 3,284 | 52,552 |
| strict | 47,582 | 2,961 | 50,543 |
| raw | 30 | 0 | 30 |
| module | 827 | 20 | 847 |

## Module evidence

Each [Module goal](../../test262/README.md#module-graphs) counts once. Only matching outcomes earn coverage. [Engine differences and diagnostics](differences.md) have separate receipts. The last column counts roots with no receipt.

| Expected outcome | Match | Disagreement | No engine result | Diagnostic | Unchecked |
| --- | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 581 | 18 | 0 | 1 | 0 |
| Syntax or early error | 205 | 0 | 0 | 0 | 0 |
| Resolution error | 33 | 1 | 0 | 0 | 0 |
| Runtime exception | 8 | 0 | 0 | 0 | 0 |
| All 847 modules | 827 | 19 | 0 | 1 | 0 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 1,233 |
| Engine disagreement | 722 |
| Additional harness | 658 |
| No engine result | 203 |
| Proposal difference | 165 |
| Host assumption | 122 |
| Edition difference | 83 |
| Unhandled rejection | 52 |
| Implementation-defined rendering | 42 |
| Declaration completion | 32 |
| Implementation-defined approximation | 29 |
| Relative time sign | 12 |
| Global binding | 2 |
| Enumeration order | 2 |
| Switch completion | 2 |
| Async completion | 2 |
| Swallowed assertion | 1 |

## Engine disagreements

Lean proves the expected outcome for **722 additional files** (1,179 variants) where the pinned Node.js result differs. These remain pending in the chart and totals. [Inspect the discrepancies](../../test262/README.md#engine-disagreements) or [browse the affected files](differences.md).

The [Lean-only cases](differences.md#no-engine-result) add **203 files** (406 variants) for which the pinned engine provided no usable diagnostic. They also remain pending.

[Separate diagnostics](differences.md#separate-diagnostics) cover **544 files** (1,035 variants). These proofs explain a different edition or a remaining effect. The files stay pending.

## History

The graph shows every milestone from the [empty baseline](https://github.com/kazhiramatsu/javascript-lean/tree/d968d78f258a9185299d39c8c2e409f7fe196a61) through the latest result. The [first Test262 proofs](https://github.com/kazhiramatsu/javascript-lean/commit/91e0993d95abdcd6e54548f98126c94c911d80c8) landed on December 27, 2026 (JST). Each step represents a distinct set of checked paths and modes. Dates use Japan Standard Time. Earlier dates come from the first main-branch commit that included each milestone. New milestones use the date of the reviewed report.

| # | Date (JST) | Milestone | Proved files | Proved variants |
| ---: | --- | --- | ---: | ---: |
| 0 | 2026-12-27 | Before Test262 | 0 | 0 |
| 1 | 2026-12-27 | Primitives and syntax errors | 53 | 100 |
| 2 | 2026-12-27 | Assignment targets and decimals | 393 | 741 |
| 3 | 2026-12-27 | Methods and early errors | 1,544 | 2,998 |
| 4 | 2026-12-27 | Constructors and string escapes | 1,925 | 3,738 |
| 5 | 2026-12-27 | Classes and early errors | 4,487 | 8,778 |
| 6 | 2026-12-27 | Promises and object effects | 5,650 | 10,862 |
| 7 | 2026-12-27 | Module resolution and async iteration | 7,187 | 13,710 |
| 8 | 2026-12-27 | Binding patterns and error coverage | 13,561 | 26,427 |
| 9 | 2026-12-27 | Assignment targets and Promise methods | 15,514 | 30,236 |
| 10 | 2026-12-27 | Generators and array callbacks | 20,249 | 39,636 |
| 11 | 2026-12-27 | Live modules and async control flow | 24,728 | 48,042 |
| 12 | 2026-12-27 | Async module graphs and intrinsic properties | 25,840 | 50,070 |
| 13 | 2026-12-27 | Dynamic imports and Promise diagnostics | 26,421 | 51,202 |
| 14 | 2026-12-28 | Super + RegExp + numeric literals | 29,617 | 57,310 |
| 15 | 2026-12-28 | Binary + iterator + class semantics | 30,380 | 58,732 |
| 16 | 2026-12-28 | Unicode and async functions | 30,770 | 59,512 |
| 17 | 2026-12-28 | String calls and deferred evaluation | 31,460 | 60,811 |
| 18 | 2026-12-28 | Temporal metadata and statement completions | 32,444 | 62,775 |
| 19 | 2026-12-28 | Temporal receivers and collection iteration | 33,122 | 64,126 |
| 20 | 2026-12-28 | ISO errors and live Set operations | 33,592 | 65,056 |
| 21 | 2026-12-28 | ISO strings and asynchronous iteration | 33,910 | 65,689 |
| 22 | 2026-12-28 | Native Map insertion and regular expressions | 34,131 | 66,129 |
| 23 | 2026-12-28 | Temporal argument order and RegExp captures | 34,308 | 66,477 |
| 24 | 2026-12-28 | Iterator helpers and calendar identifiers | 34,746 | 67,351 |
| 25 | 2026-12-28 | Iterator reentry and calendar fields | 35,217 | 68,284 |
| 26 | 2026-12-28 | Date arguments and rounded differences | 35,614 | 69,078 |
| 27 | 2026-12-28 | Date effects and RegExp context | 36,055 | 69,945 |
| 28 | 2026-12-28 | Linked calls and ISO dates | 37,380 | 72,154 |
| 29 | 2026-12-28 | Host clocks and prototype properties | 38,095 | 73,395 |
| 30 | 2026-12-28 | eval RegExp and array effects 38508 | 38,508 | 74,172 |
| 31 | 2026-12-29 | 38915 including resource disposal and eval | 38,915 | 74,984 |
| 32 | 2026-12-29 | 39038 including Promise queue proofs | 39,038 | 75,215 |
| 33 | 2026-12-29 | 39133 including generator return proofs | 39,133 | 75,402 |
| 34 | 2026-12-29 | 39815 including typed callback proofs | 39,815 | 76,748 |
| 35 | 2026-12-29 | 40386 plus audited species arity splits | 40,386 | 77,871 |
| 36 | 2026-12-29 | 41176 and direct eval scope | 41,176 | 79,396 |
| 37 | 2026-12-29 | 42596 files and deferred module cycles | 42,596 | 81,856 |
| 38 | 2026-12-29 | 43107 files and typed module dependencies | 43,107 | 82,685 |
| 39 | 2026-12-29 | 43323 files and module disposal | 43,323 | 83,095 |
| 40 | 2026-12-29 | 43517 files with smaller parser | 43,517 | 83,474 |
| 41 | 2026-12-29 | 43651 files with all IsHTMLDDA cases | 43,651 | 83,742 |
| 42 | 2026-12-29 | 43732 files with calendar chaining | 43,732 | 83,904 |
| 43 | 2026-12-29 | 43836 files with month boundaries | 43,836 | 84,112 |
| 44 | 2026-12-29 | 44621 files and calendar balancing | 44,621 | 85,682 |
| 45 | 2026-12-30 | 45410 files and dated proof history | 45,410 | 87,258 |
| 46 | 2026-12-30 | 45620 files and immutable byte writes | 45,620 | 87,678 |
| 47 | 2026-12-30 | 46065 files and composition across calls | 46,065 | 88,567 |
| 48 | 2026-12-30 | 46275 files with duration conversions | 46,275 | 88,975 |
| 49 | 2026-12-30 | 46480 files and ASI completion values | 46,480 | 89,384 |
| 50 | 2026-12-30 | 46797 files and temporal rounding | 46,797 | 90,006 |
| 51 | 2026-12-30 | 47189 files and resource disposal | 47,189 | 90,787 |
| 52 | 2026-12-30 | 47493 files and fixed-offset conversions | 47,493 | 91,393 |
| 53 | 2026-12-30 | 48652 files and pinned diagnostic totals | 48,652 | 93,553 |
| 54 | 2026-12-30 | 48839 files and calendar field checks | 48,839 | 93,923 |
| 55 | 2026-12-30 | 48968 files and resource disposal checks | 48,968 | 94,181 |
| 56 | 2026-12-30 | 49089 files and property helper checks | 49,089 | 94,423 |
| 57 | 2026-12-30 | 49295 files and all harness Scripts | 49,295 | 94,835 |
| 58 | 2026-12-31 | 49609 files and 95458 modes | 49,609 | 95,458 |
| 59 | 2026-12-31 | 49800 files and 95834 modes | 49,800 | 95,834 |
| 60 | 2026-12-31 | 50238 files and 96701 modes | 50,238 | 96,701 |
| 61 | 2026-12-31 | 50451 files and 97124 modes | 50,451 | 97,124 |
| 62 | 2026-12-31 | 50552 files and 97323 modes | 50,552 | 97,323 |
| 63 | 2026-12-31 | 50621 files and 97455 modes | 50,621 | 97,455 |
| 64 | 2026-12-31 | 50750 files and 97707 modes | 50,750 | 97,707 |

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
| accessorBuiltin | [1–5](proved-accessorBuiltin-1.md) | 5 | 10 |
| accessorCapture | [1–1](proved-accessorCapture-1.md) | 1 | 2 |
| accessorCatalogue | [1–9](proved-accessorCatalogue-1.md) | 9 | 18 |
| accessorSurface | [1–33](proved-accessorSurface-1.md) | 33 | 66 |
| activationImmediate | [1–2](proved-activationImmediate-1.md) | 2 | 4 |
| activationScopeSloppy | [1–2](proved-activationScopeSloppy-1.md) | 2 | 2 |
| activationScopeStrict | [1–3](proved-activationScopeStrict-1.md) | 3 | 3 |
| additionPrimitive | [1–5](proved-additionPrimitive-1.md) | 5 | 10 |
| aggregateFields | [1–2](proved-aggregateFields-1.md) | 2 | 4 |
| aggregateFieldsProperty | [1–4](proved-aggregateFieldsProperty-1.md) | 4 | 8 |
| aggregateIter | [1–1](proved-aggregateIter-1.md) | 1 | 2 |
| aggregateIterArray | [1–1](proved-aggregateIterArray-1.md) | 1 | 2 |
| aggregateIterOrder | [1–1](proved-aggregateIterOrder-1.md) | 1 | 2 |
| aggregateTarget | [1–3](proved-aggregateTarget-1.md) | 3 | 6 |
| aggregateTargetEval | [1–1](proved-aggregateTargetEval-1.md) | 1 | 2 |
| annexAlias | [1–3](proved-annexAlias-1.md) | 3 | 6 |
| annexBarrier | [1–112](proved-annexBarrier-1.md) | 112 | 112 |
| annexBinding | [1–64](proved-annexBinding-1.md) | 64 | 64 |
| annexCallTarget | [1–7](proved-annexCallTarget-1.md) | 7 | 7 |
| annexCapture | [1–16](proved-annexCapture-1.md) | 16 | 16 |
| annexCatch | [1–5](proved-annexCatch-1.md) | 5 | 10 |
| annexClosure | [1–24](proved-annexClosure-1.md) | 24 | 24 |
| annexCollision | [1–1](proved-annexCollision-1.md) | 1 | 1 |
| annexConflict | [1–144](proved-annexConflict-1.md) | 144 | 144 |
| annexConstructors | [1–16](proved-annexConstructors-1.md) | 16 | 32 |
| annexDateBrand | [1–2](proved-annexDateBrand-1.md) | 2 | 4 |
| annexDateHook | [1–2](proved-annexDateHook-1.md) | 2 | 4 |
| annexDateObject | [1–2](proved-annexDateObject-1.md) | 2 | 4 |
| annexDateThrow | [1–1](proved-annexDateThrow-1.md) | 1 | 2 |
| annexDateYear | [1–6](proved-annexDateYear-1.md) | 6 | 12 |
| annexDynamicComment | [1–6](proved-annexDynamicComment-1.md) | 6 | 12 |
| annexEscape | [1–13](proved-annexEscape-1.md) | 13 | 26 |
| annexEscapeHooks | [1–10](proved-annexEscapeHooks-1.md) | 10 | 20 |
| annexEscapeScalar | [1–4](proved-annexEscapeScalar-1.md) | 4 | 8 |
| annexEscapeSurface | [1–2](proved-annexEscapeSurface-1.md) | 2 | 4 |
| annexEscapeSurfaceProperty | [1–2](proved-annexEscapeSurfaceProperty-1.md) | 2 | 4 |
| annexEval | [1–168](proved-annexEval-1.md) | 168 | 168 |
| annexForIn | [1–1](proved-annexForIn-1.md) | 1 | 1 |
| annexGlobal | [1–16](proved-annexGlobal-1.md) | 16 | 16 |
| annexHtml | [1–30](proved-annexHtml-1.md) | 30 | 60 |
| annexLabel | [1–1](proved-annexLabel-1.md) | 1 | 1 |
| annexLocal | [1–4](proved-annexLocal-1.md) | 4 | 4 |
| annexMethods | [1–56](proved-annexMethods-1.md) | 56 | 112 |
| annexOverwrite | [1–16](proved-annexOverwrite-1.md) | 16 | 16 |
| annexParameter | [1–40](proved-annexParameter-1.md) | 40 | 40 |
| annexProperty | [1–48](proved-annexProperty-1.md) | 48 | 48 |
| annexRealm | [1–1](proved-annexRealm-1.md) | 1 | 2 |
| annexResolution | [1–4](proved-annexResolution-1.md) | 4 | 4 |
| annexScript | [1–88](proved-annexScript-1.md) | 88 | 88 |
| applyEffects | [1–5](proved-applyEffects-1.md) | 5 | 10 |
| applyEffectsRest | [1–1](proved-applyEffectsRest-1.md) | 1 | 2 |
| argumentBagTag | [1–1](proved-argumentBagTag-1.md) | 1 | 2 |
| argumentCallee | [1–1](proved-argumentCallee-1.md) | 1 | 1 |
| argumentCalls | [1–110](proved-argumentCalls-1.md) | 110 | 220 |
| argumentContexts | [1–4](proved-argumentContexts-1.md) | 4 | 4 |
| argumentContextsProperties | [1–3](proved-argumentContextsProperties-1.md) | 3 | 5 |
| argumentDefaults | [1–28](proved-argumentDefaults-1.md) | 28 | 56 |
| argumentEscape | [1–2](proved-argumentEscape-1.md) | 2 | 4 |
| argumentIsolation | [1–1](proved-argumentIsolation-1.md) | 1 | 1 |
| argumentIteratorFrames | [1–1](proved-argumentIteratorFrames-1.md) | 1 | 1 |
| argumentLengthView | [1–1](proved-argumentLengthView-1.md) | 1 | 2 |
| argumentLoopEdit | [1–1](proved-argumentLoopEdit-1.md) | 1 | 2 |
| argumentMap | [1–38](proved-argumentMap-1.md) | 38 | 46 |
| argumentMapProperties | [1–86](proved-argumentMapProperties-1.md) | 86 | 145 |
| argumentOwnAttributes | [1–1](proved-argumentOwnAttributes-1.md) | 1 | 1 |
| argumentParamShadow | [1–1](proved-argumentParamShadow-1.md) | 1 | 1 |
| argumentPoisonMetadata | [1–1](proved-argumentPoisonMetadata-1.md) | 1 | 2 |
| argumentProbes | [1–18](proved-argumentProbes-1.md) | 18 | 27 |
| argumentProbesProperties | [1–1](proved-argumentProbesProperties-1.md) | 1 | 2 |
| arrayAccessor | [1–60](proved-arrayAccessor-1.md) | 60 | 120 |
| arrayAlphabet | [1–8](proved-arrayAlphabet-1.md) | 8 | 16 |
| arrayAt | [1–4](proved-arrayAt-1.md) | 4 | 8 |
| arrayBare | [1–1](proved-arrayBare-1.md) | 1 | 2 |
| arrayBarrierSloppy | [1–9](proved-arrayBarrierSloppy-1.md) | 9 | 9 |
| arrayBorrow | [1–5](proved-arrayBorrow-1.md) | 5 | 10 |
| arrayBorrowCompare | [1–1](proved-arrayBorrowCompare-1.md) | 1 | 2 |
| arrayBoundary | [1–2](proved-arrayBoundary-1.md) | 2 | 4 |
| arrayBrands | [1–4](proved-arrayBrands-1.md) | 4 | 8 |
| arrayCallback | [1–400](proved-arrayCallback-1.md) | 400 | 800 |
| arrayCallback | [401–664](proved-arrayCallback-2.md) | 264 | 528 |
| arrayCallbackFrames | [1–229](proved-arrayCallbackFrames-1.md) | 229 | 458 |
| arrayCoercion | [1–8](proved-arrayCoercion-1.md) | 8 | 16 |
| arrayConcat | [1–26](proved-arrayConcat-1.md) | 26 | 52 |
| arrayConcatAccess | [1–1](proved-arrayConcatAccess-1.md) | 1 | 2 |
| arrayConcatClass | [1–1](proved-arrayConcatClass-1.md) | 1 | 2 |
| arrayConcatCompare | [1–7](proved-arrayConcatCompare-1.md) | 7 | 14 |
| arrayConcatCreate | [1–1](proved-arrayConcatCreate-1.md) | 1 | 2 |
| arrayConcatCreateProperty | [1–2](proved-arrayConcatCreateProperty-1.md) | 2 | 4 |
| arrayConcatItems | [1–1](proved-arrayConcatItems-1.md) | 1 | 2 |
| arrayConcatItemsCompare | [1–3](proved-arrayConcatItemsCompare-1.md) | 3 | 6 |
| arrayConcatItemsSloppy | [1–1](proved-arrayConcatItemsSloppy-1.md) | 1 | 1 |
| arrayConcatProto | [1–2](proved-arrayConcatProto-1.md) | 2 | 4 |
| arrayConcatProxy | [1–4](proved-arrayConcatProxy-1.md) | 4 | 8 |
| arrayConcatSparse | [1–1](proved-arrayConcatSparse-1.md) | 1 | 2 |
| arrayConfigGuard | [1–1](proved-arrayConfigGuard-1.md) | 1 | 2 |
| arrayCopy | [1–9](proved-arrayCopy-1.md) | 9 | 18 |
| arrayCopyCompare | [1–4](proved-arrayCopyCompare-1.md) | 4 | 8 |
| arrayCopyOrder | [1–7](proved-arrayCopyOrder-1.md) | 7 | 14 |
| arrayCreated | [1–10](proved-arrayCreated-1.md) | 10 | 20 |
| arrayCut | [1–4](proved-arrayCut-1.md) | 4 | 8 |
| arrayDelete | [1–14](proved-arrayDelete-1.md) | 14 | 28 |
| arrayEdge | [1–3](proved-arrayEdge-1.md) | 3 | 6 |
| arrayEdgeCompare | [1–1](proved-arrayEdgeCompare-1.md) | 1 | 2 |
| arrayEdit | [1–132](proved-arrayEdit-1.md) | 132 | 264 |
| arrayEffects | [1–21](proved-arrayEffects-1.md) | 21 | 42 |
| arrayFlat | [1–5](proved-arrayFlat-1.md) | 5 | 10 |
| arrayFlatCompare | [1–9](proved-arrayFlatCompare-1.md) | 9 | 18 |
| arrayFlatLike | [1–1](proved-arrayFlatLike-1.md) | 1 | 2 |
| arrayFlatLikeCompare | [1–1](proved-arrayFlatLikeCompare-1.md) | 1 | 2 |
| arrayFlatProxy | [1–2](proved-arrayFlatProxy-1.md) | 2 | 4 |
| arrayFlatSpecies | [1–1](proved-arrayFlatSpecies-1.md) | 1 | 2 |
| arrayFlatSpeciesCompare | [1–3](proved-arrayFlatSpeciesCompare-1.md) | 3 | 6 |
| arrayFlatSpeciesProperties | [1–1](proved-arrayFlatSpeciesProperties-1.md) | 1 | 2 |
| arrayFlatStrict | [1–1](proved-arrayFlatStrict-1.md) | 1 | 1 |
| arrayFlatTyped | [1–2](proved-arrayFlatTyped-1.md) | 2 | 4 |
| arrayFormals | [1–4](proved-arrayFormals-1.md) | 4 | 8 |
| arrayForward | [1–40](proved-arrayForward-1.md) | 40 | 80 |
| arrayHas | [1–2](proved-arrayHas-1.md) | 2 | 4 |
| arrayHiddenIndex | [1–1](proved-arrayHiddenIndex-1.md) | 1 | 2 |
| arrayHolder | [1–5](proved-arrayHolder-1.md) | 5 | 10 |
| arrayHook | [1–8](proved-arrayHook-1.md) | 8 | 16 |
| arrayHost | [1–16](proved-arrayHost-1.md) | 16 | 32 |
| arrayIncludes | [1–2](proved-arrayIncludes-1.md) | 2 | 4 |
| arrayIncludesCompare | [1–1](proved-arrayIncludesCompare-1.md) | 1 | 2 |
| arrayInherited | [1–14](proved-arrayInherited-1.md) | 14 | 28 |
| arrayIntrinsic | [1–1](proved-arrayIntrinsic-1.md) | 1 | 2 |
| arrayIteratorProperty | [1–1](proved-arrayIteratorProperty-1.md) | 1 | 2 |
| arrayIteratorTag | [1–2](proved-arrayIteratorTag-1.md) | 2 | 4 |
| arrayJoin | [1–17](proved-arrayJoin-1.md) | 17 | 34 |
| arrayJoinGrowth | [1–2](proved-arrayJoinGrowth-1.md) | 2 | 4 |
| arrayLengthRestore | [1–2](proved-arrayLengthRestore-1.md) | 2 | 4 |
| arrayLiteral | [1–10](proved-arrayLiteral-1.md) | 10 | 20 |
| arrayLive | [1–7](proved-arrayLive-1.md) | 7 | 14 |
| arrayLocaleArgs | [1–1](proved-arrayLocaleArgs-1.md) | 1 | 2 |
| arrayLocked | [1–2](proved-arrayLocked-1.md) | 2 | 4 |
| arrayLockedSloppy | [1–1](proved-arrayLockedSloppy-1.md) | 1 | 1 |
| arrayLockedStrict | [1–1](proved-arrayLockedStrict-1.md) | 1 | 1 |
| arrayNeedle | [1–8](proved-arrayNeedle-1.md) | 8 | 16 |
| arrayOf | [1–10](proved-arrayOf-1.md) | 10 | 20 |
| arrayOfHelper | [1–1](proved-arrayOfHelper-1.md) | 1 | 2 |
| arrayOffset | [1–8](proved-arrayOffset-1.md) | 8 | 16 |
| arrayOrder | [1–8](proved-arrayOrder-1.md) | 8 | 16 |
| arrayPrepare | [1–14](proved-arrayPrepare-1.md) | 14 | 28 |
| arrayPrimitive | [1–2](proved-arrayPrimitive-1.md) | 2 | 4 |
| arrayProbesSloppy | [1–2](proved-arrayProbesSloppy-1.md) | 2 | 2 |
| arrayPrototypeIndex | [1–1](proved-arrayPrototypeIndex-1.md) | 1 | 2 |
| arrayRange | [1–37](proved-arrayRange-1.md) | 37 | 74 |
| arrayRangeAbrupt | [1–7](proved-arrayRangeAbrupt-1.md) | 7 | 14 |
| arrayRangeCompare | [1–50](proved-arrayRangeCompare-1.md) | 50 | 100 |
| arrayRatings | [1–4](proved-arrayRatings-1.md) | 4 | 8 |
| arrayScript | [1–64](proved-arrayScript-1.md) | 64 | 128 |
| arraySearch | [1–212](proved-arraySearch-1.md) | 212 | 424 |
| arraySequence | [1–3](proved-arraySequence-1.md) | 3 | 6 |
| arraySequenceConstructor | [1–1](proved-arraySequenceConstructor-1.md) | 1 | 2 |
| arraySetter | [1–9](proved-arraySetter-1.md) | 9 | 18 |
| arrayShadow | [1–25](proved-arrayShadow-1.md) | 25 | 50 |
| arrayShorten | [1–2](proved-arrayShorten-1.md) | 2 | 4 |
| arraySigned | [1–3](proved-arraySigned-1.md) | 3 | 6 |
| arraySize | [1–2](proved-arraySize-1.md) | 2 | 4 |
| arraySizeOrder | [1–1](proved-arraySizeOrder-1.md) | 1 | 2 |
| arraySizeOrderHints | [1–1](proved-arraySizeOrderHints-1.md) | 1 | 2 |
| arraySizeRealm | [1–1](proved-arraySizeRealm-1.md) | 1 | 2 |
| arraySort | [1–27](proved-arraySort-1.md) | 27 | 54 |
| arraySortCompare | [1–10](proved-arraySortCompare-1.md) | 10 | 20 |
| arraySortHooks | [1–1](proved-arraySortHooks-1.md) | 1 | 2 |
| arraySortInvalid | [1–2](proved-arraySortInvalid-1.md) | 2 | 4 |
| arraySortPairSloppy | [1–1](proved-arraySortPairSloppy-1.md) | 1 | 1 |
| arraySortResize | [1–2](proved-arraySortResize-1.md) | 2 | 4 |
| arraySparse | [1–9](proved-arraySparse-1.md) | 9 | 18 |
| arraySpecies | [1–27](proved-arraySpecies-1.md) | 27 | 54 |
| arraySpeciesCapture | [1–7](proved-arraySpeciesCapture-1.md) | 7 | 14 |
| arraySpeciesEdit | [1–28](proved-arraySpeciesEdit-1.md) | 28 | 56 |
| arraySpeciesEditProperty | [1–4](proved-arraySpeciesEditProperty-1.md) | 4 | 8 |
| arraySpeciesEditRealm | [1–6](proved-arraySpeciesEditRealm-1.md) | 6 | 12 |
| arraySpeciesProbe | [1–5](proved-arraySpeciesProbe-1.md) | 5 | 10 |
| arraySpeciesProperty | [1–4](proved-arraySpeciesProperty-1.md) | 4 | 8 |
| arraySpeciesRealm | [1–4](proved-arraySpeciesRealm-1.md) | 4 | 8 |
| arraySpliceWrites | [1–1](proved-arraySpliceWrites-1.md) | 1 | 2 |
| arraySpliceWritesLog | [1–1](proved-arraySpliceWritesLog-1.md) | 1 | 2 |
| arrayThis | [1–6](proved-arrayThis-1.md) | 6 | 12 |
| arrayThisSloppy | [1–15](proved-arrayThisSloppy-1.md) | 15 | 15 |
| arrayWritableProbe | [1–1](proved-arrayWritableProbe-1.md) | 1 | 2 |
| arrayZero | [1–11](proved-arrayZero-1.md) | 11 | 22 |
| arrowBindings | [1–20](proved-arrowBindings-1.md) | 20 | 40 |
| arrowBindingsSloppy | [1–6](proved-arrowBindingsSloppy-1.md) | 6 | 6 |
| arrowCapture | [1–5](proved-arrowCapture-1.md) | 5 | 10 |
| arrowCaptureSloppy | [1–1](proved-arrowCaptureSloppy-1.md) | 1 | 1 |
| arrowEnvironment | [1–1](proved-arrowEnvironment-1.md) | 1 | 2 |
| arrowEnvironmentSloppy | [1–6](proved-arrowEnvironmentSloppy-1.md) | 6 | 6 |
| arrowEnvironmentStrict | [1–1](proved-arrowEnvironmentStrict-1.md) | 1 | 1 |
| arrowShape | [1–6](proved-arrowShape-1.md) | 6 | 12 |
| arrowSuper | [1–4](proved-arrowSuper-1.md) | 4 | 8 |
| asiCall | [1–11](proved-asiCall-1.md) | 11 | 22 |
| asiFlow | [1–56](proved-asiFlow-1.md) | 56 | 112 |
| assign | [1–27](proved-assign-1.md) | 27 | 54 |
| assignArray | [1–1](proved-assignArray-1.md) | 1 | 2 |
| assignCompare | [1–1](proved-assignCompare-1.md) | 1 | 2 |
| assignProxy | [1–3](proved-assignProxy-1.md) | 3 | 6 |
| assignProxyCompare | [1–1](proved-assignProxyCompare-1.md) | 1 | 2 |
| assignment | [1–340](proved-assignment-1.md) | 340 | 641 |
| assignmentClose | [1–4](proved-assignmentClose-1.md) | 4 | 8 |
| assignmentDeleted | [1–2](proved-assignmentDeleted-1.md) | 2 | 2 |
| assignmentDescriptor | [1–3](proved-assignmentDescriptor-1.md) | 3 | 6 |
| assignmentGlobal | [1–4](proved-assignmentGlobal-1.md) | 4 | 4 |
| assignmentOrder | [1–2](proved-assignmentOrder-1.md) | 2 | 4 |
| assignmentOrderWith | [1–1](proved-assignmentOrderWith-1.md) | 1 | 1 |
| assignmentPattern | [1–1](proved-assignmentPattern-1.md) | 1 | 2 |
| assignmentProperty | [1–9](proved-assignmentProperty-1.md) | 9 | 18 |
| assignmentReadonly | [1–7](proved-assignmentReadonly-1.md) | 7 | 7 |
| assignmentSilent | [1–2](proved-assignmentSilent-1.md) | 2 | 2 |
| assignmentVariable | [1–13](proved-assignmentVariable-1.md) | 13 | 26 |
| async | [1–42](proved-async-1.md) | 42 | 84 |
| asyncActivation | [1–3](proved-asyncActivation-1.md) | 3 | 6 |
| asyncActivationHelper | [1–1](proved-asyncActivationHelper-1.md) | 1 | 1 |
| asyncActivationSloppy | [1–1](proved-asyncActivationSloppy-1.md) | 1 | 1 |
| asyncArgumentCalls | [1–60](proved-asyncArgumentCalls-1.md) | 60 | 120 |
| asyncAtomicAgent | [1–10](proved-asyncAtomicAgent-1.md) | 10 | 20 |
| asyncAtomicBoundary | [1–2](proved-asyncAtomicBoundary-1.md) | 2 | 4 |
| asyncAtomicDeadline | [1–1](proved-asyncAtomicDeadline-1.md) | 1 | 2 |
| asyncAtomicExpiry | [1–2](proved-asyncAtomicExpiry-1.md) | 2 | 4 |
| asyncAtomicFast | [1–8](proved-asyncAtomicFast-1.md) | 8 | 16 |
| asyncAtomicImmediate | [1–8](proved-asyncAtomicImmediate-1.md) | 8 | 16 |
| asyncAtomicNotify | [1–3](proved-asyncAtomicNotify-1.md) | 3 | 6 |
| asyncAwaitOrder | [1–3](proved-asyncAwaitOrder-1.md) | 3 | 6 |
| asyncAwaitReaction | [1–7](proved-asyncAwaitReaction-1.md) | 7 | 14 |
| asyncBinding | [1–400](proved-asyncBinding-1.md) | 400 | 800 |
| asyncBinding | [401–800](proved-asyncBinding-2.md) | 400 | 800 |
| asyncBinding | [801–1,200](proved-asyncBinding-3.md) | 400 | 800 |
| asyncBinding | [1,201–1,368](proved-asyncBinding-4.md) | 168 | 336 |
| asyncBindingCompare | [1–24](proved-asyncBindingCompare-1.md) | 24 | 48 |
| asyncBindingProperties | [1–72](proved-asyncBindingProperties-1.md) | 72 | 144 |
| asyncChainAwait | [1–3](proved-asyncChainAwait-1.md) | 3 | 6 |
| asyncChainReturn | [1–1](proved-asyncChainReturn-1.md) | 1 | 2 |
| asyncClassAll | [1–120](proved-asyncClassAll-1.md) | 120 | 240 |
| asyncClassBare | [1–16](proved-asyncClassBare-1.md) | 16 | 32 |
| asyncClassSuper | [1–2](proved-asyncClassSuper-1.md) | 2 | 4 |
| asyncClose | [1–4](proved-asyncClose-1.md) | 4 | 8 |
| asyncDelegate | [1–400](proved-asyncDelegate-1.md) | 400 | 800 |
| asyncDelegate | [401–588](proved-asyncDelegate-2.md) | 188 | 376 |
| asyncDisposeDescriptor | [1–3](proved-asyncDisposeDescriptor-1.md) | 3 | 6 |
| asyncDisposeReturn | [1–3](proved-asyncDisposeReturn-1.md) | 3 | 6 |
| asyncDisposeSurface | [1–2](proved-asyncDisposeSurface-1.md) | 2 | 4 |
| asyncDynamic | [1–80](proved-asyncDynamic-1.md) | 80 | 160 |
| asyncDynamicArgument | [1–22](proved-asyncDynamicArgument-1.md) | 22 | 44 |
| asyncDynamicArgumentSloppy | [1–2](proved-asyncDynamicArgumentSloppy-1.md) | 2 | 2 |
| asyncDynamicCoerce | [1–1](proved-asyncDynamicCoerce-1.md) | 1 | 2 |
| asyncDynamicErrored | [1–1](proved-asyncDynamicErrored-1.md) | 1 | 2 |
| asyncDynamicEval | [1–1](proved-asyncDynamicEval-1.md) | 1 | 2 |
| asyncDynamicForAwait | [1–1](proved-asyncDynamicForAwait-1.md) | 1 | 2 |
| asyncDynamicForAwaitGenerator | [1–1](proved-asyncDynamicForAwaitGenerator-1.md) | 1 | 2 |
| asyncDynamicIndirect | [1–1](proved-asyncDynamicIndirect-1.md) | 1 | 2 |
| asyncDynamicOnce | [1–1](proved-asyncDynamicOnce-1.md) | 1 | 2 |
| asyncDynamicOnceScript | [1–1](proved-asyncDynamicOnceScript-1.md) | 1 | 2 |
| asyncDynamicOptionFault | [1–8](proved-asyncDynamicOptionFault-1.md) | 8 | 16 |
| asyncDynamicOptionLoad | [1–9](proved-asyncDynamicOptionLoad-1.md) | 9 | 18 |
| asyncDynamicOptionLoadSloppy | [1–1](proved-asyncDynamicOptionLoadSloppy-1.md) | 1 | 1 |
| asyncDynamicReuse | [1–2](proved-asyncDynamicReuse-1.md) | 2 | 4 |
| asyncDynamicThis | [1–1](proved-asyncDynamicThis-1.md) | 1 | 2 |
| asyncDynamicUpdate | [1–1](proved-asyncDynamicUpdate-1.md) | 1 | 2 |
| asyncDynamicYieldPair | [1–1](proved-asyncDynamicYieldPair-1.md) | 1 | 2 |
| asyncElements | [1–288](proved-asyncElements-1.md) | 288 | 576 |
| asyncErmAbrupt | [1–8](proved-asyncErmAbrupt-1.md) | 8 | 16 |
| asyncErmClosed | [1–4](proved-asyncErmClosed-1.md) | 4 | 8 |
| asyncErmDiscard | [1–1](proved-asyncErmDiscard-1.md) | 1 | 2 |
| asyncErmFailure | [1–2](proved-asyncErmFailure-1.md) | 2 | 4 |
| asyncErmFlow | [1–5](proved-asyncErmFlow-1.md) | 5 | 10 |
| asyncErmLoop | [1–3](proved-asyncErmLoop-1.md) | 3 | 6 |
| asyncErmOrder | [1–5](proved-asyncErmOrder-1.md) | 5 | 10 |
| asyncErmState | [1–2](proved-asyncErmState-1.md) | 2 | 4 |
| asyncErmSuppressed | [1–5](proved-asyncErmSuppressed-1.md) | 5 | 10 |
| asyncErmYield | [1–1](proved-asyncErmYield-1.md) | 1 | 2 |
| asyncEvalDefaultSloppy | [1–5](proved-asyncEvalDefaultSloppy-1.md) | 5 | 5 |
| asyncEvalParams | [1–16](proved-asyncEvalParams-1.md) | 16 | 16 |
| asyncForBinding | [1–400](proved-asyncForBinding-1.md) | 400 | 800 |
| asyncForBinding | [401–504](proved-asyncForBinding-2.md) | 104 | 208 |
| asyncForBindingProperties | [1–36](proved-asyncForBindingProperties-1.md) | 36 | 72 |
| asyncForOfUsingDraft | [1–1](proved-asyncForOfUsingDraft-1.md) | 1 | 2 |
| asyncForWrite | [1–148](proved-asyncForWrite-1.md) | 148 | 267 |
| asyncForWriteProperties | [1–40](proved-asyncForWriteProperties-1.md) | 40 | 80 |
| asyncForYield | [1–14](proved-asyncForYield-1.md) | 14 | 28 |
| asyncForbidden | [1–85](proved-asyncForbidden-1.md) | 85 | 85 |
| asyncFromHelpers | [1–17](proved-asyncFromHelpers-1.md) | 17 | 34 |
| asyncFromSync | [1–20](proved-asyncFromSync-1.md) | 20 | 40 |
| asyncGen | [1–388](proved-asyncGen-1.md) | 388 | 776 |
| asyncGeneratorAwaitRequests | [1–1](proved-asyncGeneratorAwaitRequests-1.md) | 1 | 2 |
| asyncGeneratorBrand | [1–6](proved-asyncGeneratorBrand-1.md) | 6 | 12 |
| asyncGeneratorConstruct | [1–6](proved-asyncGeneratorConstruct-1.md) | 6 | 12 |
| asyncGeneratorGetter | [1–3](proved-asyncGeneratorGetter-1.md) | 3 | 6 |
| asyncGeneratorQueue | [1–17](proved-asyncGeneratorQueue-1.md) | 17 | 34 |
| asyncGeneratorReentry | [1–5](proved-asyncGeneratorReentry-1.md) | 5 | 10 |
| asyncGeneratorRequests | [1–3](proved-asyncGeneratorRequests-1.md) | 3 | 6 |
| asyncGeneratorResource | [1–3](proved-asyncGeneratorResource-1.md) | 3 | 6 |
| asyncHarnessDone | [1–2](proved-asyncHarnessDone-1.md) | 2 | 4 |
| asyncHarnessDoneArray | [1–1](proved-asyncHarnessDoneArray-1.md) | 1 | 2 |
| asyncHarnessThrow | [1–12](proved-asyncHarnessThrow-1.md) | 12 | 24 |
| asyncHarnessThrowRealm | [1–1](proved-asyncHarnessThrowRealm-1.md) | 1 | 2 |
| asyncHarnessThrowWait | [1–1](proved-asyncHarnessThrowWait-1.md) | 1 | 2 |
| asyncHead | [1–1](proved-asyncHead-1.md) | 1 | 2 |
| asyncInterleaved | [1–3](proved-asyncInterleaved-1.md) | 3 | 6 |
| asyncIteratorClose | [1–10](proved-asyncIteratorClose-1.md) | 10 | 20 |
| asyncIteratorConstruct | [1–7](proved-asyncIteratorConstruct-1.md) | 7 | 14 |
| asyncIteratorConstructValues | [1–2](proved-asyncIteratorConstructValues-1.md) | 2 | 4 |
| asyncIteratorCopy | [1–14](proved-asyncIteratorCopy-1.md) | 14 | 28 |
| asyncIteratorCopyValues | [1–4](proved-asyncIteratorCopyValues-1.md) | 4 | 8 |
| asyncIteratorFinally | [1–1](proved-asyncIteratorFinally-1.md) | 1 | 2 |
| asyncIteratorIsolation | [1–2](proved-asyncIteratorIsolation-1.md) | 2 | 4 |
| asyncIteratorMap | [1–6](proved-asyncIteratorMap-1.md) | 6 | 12 |
| asyncIteratorMapCounter | [1–2](proved-asyncIteratorMapCounter-1.md) | 2 | 4 |
| asyncIteratorMapValues | [1–2](proved-asyncIteratorMapValues-1.md) | 2 | 4 |
| asyncIteratorNames | [1–1](proved-asyncIteratorNames-1.md) | 1 | 2 |
| asyncIteratorObserve | [1–8](proved-asyncIteratorObserve-1.md) | 8 | 16 |
| asyncIteratorProxy | [1–1](proved-asyncIteratorProxy-1.md) | 1 | 2 |
| asyncIteratorReject | [1–11](proved-asyncIteratorReject-1.md) | 11 | 22 |
| asyncIteratorThenable | [1–13](proved-asyncIteratorThenable-1.md) | 13 | 26 |
| asyncIteratorThenableValues | [1–2](proved-asyncIteratorThenableValues-1.md) | 2 | 4 |
| asyncIteratorThis | [1–1](proved-asyncIteratorThis-1.md) | 1 | 2 |
| asyncIteratorThisSloppy | [1–2](proved-asyncIteratorThisSloppy-1.md) | 2 | 2 |
| asyncIteratorThisStrict | [1–2](proved-asyncIteratorThisStrict-1.md) | 2 | 2 |
| asyncIteratorTwin | [1–1](proved-asyncIteratorTwin-1.md) | 1 | 2 |
| asyncIteratorWait | [1–1](proved-asyncIteratorWait-1.md) | 1 | 2 |
| asyncLiteralSuper | [1–2](proved-asyncLiteralSuper-1.md) | 2 | 4 |
| asyncMissing | [1–16](proved-asyncMissing-1.md) | 16 | 32 |
| asyncNamedScopeSloppy | [1–6](proved-asyncNamedScopeSloppy-1.md) | 6 | 6 |
| asyncNamedScopeStrict | [1–6](proved-asyncNamedScopeStrict-1.md) | 6 | 6 |
| asyncNativeError | [1–5](proved-asyncNativeError-1.md) | 5 | 10 |
| asyncNull | [1–1](proved-asyncNull-1.md) | 1 | 2 |
| asyncOptionalAwait | [1–1](proved-asyncOptionalAwait-1.md) | 1 | 2 |
| asyncParams | [1–129](proved-asyncParams-1.md) | 129 | 258 |
| asyncPrivateCall | [1–8](proved-asyncPrivateCall-1.md) | 8 | 16 |
| asyncPromiseCapability | [1–9](proved-asyncPromiseCapability-1.md) | 9 | 18 |
| asyncPromiseDispatch | [1–18](proved-asyncPromiseDispatch-1.md) | 18 | 36 |
| asyncPromiseFinally | [1–5](proved-asyncPromiseFinally-1.md) | 5 | 10 |
| asyncPromiseFinallyConstructor | [1–4](proved-asyncPromiseFinallyConstructor-1.md) | 4 | 8 |
| asyncPromiseInputs | [1–21](proved-asyncPromiseInputs-1.md) | 21 | 42 |
| asyncPromiseInputsHelper | [1–5](proved-asyncPromiseInputsHelper-1.md) | 5 | 10 |
| asyncPromiseInvoke | [1–30](proved-asyncPromiseInvoke-1.md) | 30 | 60 |
| asyncPromiseIter | [1–100](proved-asyncPromiseIter-1.md) | 100 | 200 |
| asyncPromiseMethod | [1–48](proved-asyncPromiseMethod-1.md) | 48 | 96 |
| asyncPromiseMixed | [1–4](proved-asyncPromiseMixed-1.md) | 4 | 8 |
| asyncPromiseMixedHelper | [1–1](proved-asyncPromiseMixedHelper-1.md) | 1 | 2 |
| asyncPromiseOrder | [1–20](proved-asyncPromiseOrder-1.md) | 20 | 40 |
| asyncPromiseOrderCompare | [1–2](proved-asyncPromiseOrderCompare-1.md) | 2 | 4 |
| asyncPromisePrototype | [1–6](proved-asyncPromisePrototype-1.md) | 6 | 12 |
| asyncPromiseReaction | [1–9](proved-asyncPromiseReaction-1.md) | 9 | 14 |
| asyncPromiseReactionHelper | [1–4](proved-asyncPromiseReactionHelper-1.md) | 4 | 8 |
| asyncPromiseResolve | [1–19](proved-asyncPromiseResolve-1.md) | 19 | 38 |
| asyncPromiseResolveHelper | [1–4](proved-asyncPromiseResolveHelper-1.md) | 4 | 8 |
| asyncPromiseSequence | [1–10](proved-asyncPromiseSequence-1.md) | 10 | 20 |
| asyncPromiseTry | [1–3](proved-asyncPromiseTry-1.md) | 3 | 6 |
| asyncPromiseTryArgs | [1–1](proved-asyncPromiseTryArgs-1.md) | 1 | 2 |
| asyncReject | [1–84](proved-asyncReject-1.md) | 84 | 168 |
| asyncRelationBrand | [1–1](proved-asyncRelationBrand-1.md) | 1 | 2 |
| asyncReturned | [1–66](proved-asyncReturned-1.md) | 66 | 132 |
| asyncSourceAwait | [1–1](proved-asyncSourceAwait-1.md) | 1 | 2 |
| asyncSourceDynamic | [1–4](proved-asyncSourceDynamic-1.md) | 4 | 8 |
| asyncSourceIndirect | [1–1](proved-asyncSourceIndirect-1.md) | 1 | 2 |
| asyncSourceRefusal | [1–1](proved-asyncSourceRefusal-1.md) | 1 | 2 |
| asyncSourceReject | [1–48](proved-asyncSourceReject-1.md) | 48 | 96 |
| asyncSourceText | [1–51](proved-asyncSourceText-1.md) | 51 | 102 |
| asyncSpace | [1–49](proved-asyncSpace-1.md) | 49 | 98 |
| asyncSpaceSloppy | [1–8](proved-asyncSpaceSloppy-1.md) | 8 | 8 |
| asyncSpaceStrict | [1–8](proved-asyncSpaceStrict-1.md) | 8 | 8 |
| asyncSpread | [1–24](proved-asyncSpread-1.md) | 24 | 48 |
| asyncSpreadCompare | [1–12](proved-asyncSpreadCompare-1.md) | 12 | 24 |
| asyncSum | [1–1](proved-asyncSum-1.md) | 1 | 2 |
| asyncTargetUnary | [1–1](proved-asyncTargetUnary-1.md) | 1 | 2 |
| asyncThen | [1–90](proved-asyncThen-1.md) | 90 | 180 |
| asyncThenGlobal | [1–18](proved-asyncThenGlobal-1.md) | 18 | 36 |
| asyncThenable | [1–26](proved-asyncThenable-1.md) | 26 | 52 |
| asyncThenableHelper | [1–2](proved-asyncThenableHelper-1.md) | 2 | 4 |
| asyncTicks | [1–4](proved-asyncTicks-1.md) | 4 | 8 |
| asyncWithMaskSloppy | [1–14](proved-asyncWithMaskSloppy-1.md) | 14 | 14 |
| asyncYieldFlow | [1–7](proved-asyncYieldFlow-1.md) | 7 | 14 |
| asyncYieldFlowConstructor | [1–2](proved-asyncYieldFlowConstructor-1.md) | 2 | 4 |
| asyncYieldIdentifierSloppy | [1–8](proved-asyncYieldIdentifierSloppy-1.md) | 8 | 8 |
| asyncYieldMethod | [1–8](proved-asyncYieldMethod-1.md) | 8 | 16 |
| asyncYieldStar | [1–72](proved-asyncYieldStar-1.md) | 72 | 144 |
| asyncYieldTicks | [1–3](proved-asyncYieldTicks-1.md) | 3 | 6 |
| atomicAccess | [1–1](proved-atomicAccess-1.md) | 1 | 2 |
| atomicAccessBoth | [1–18](proved-atomicAccessBoth-1.md) | 18 | 36 |
| atomicAccessHelpers | [1–16](proved-atomicAccessHelpers-1.md) | 16 | 32 |
| atomicAccessTyped | [1–25](proved-atomicAccessTyped-1.md) | 25 | 50 |
| atomicAgent | [1–8](proved-atomicAgent-1.md) | 8 | 16 |
| atomicCell | [1–10](proved-atomicCell-1.md) | 10 | 20 |
| atomicCellTyped | [1–18](proved-atomicCellTyped-1.md) | 18 | 36 |
| atomicImmediate | [1–4](proved-atomicImmediate-1.md) | 4 | 8 |
| atomicLockFreeBig | [1–1](proved-atomicLockFreeBig-1.md) | 1 | 2 |
| atomicLockFreeStable | [1–1](proved-atomicLockFreeStable-1.md) | 1 | 2 |
| atomicNotify | [1–1](proved-atomicNotify-1.md) | 1 | 2 |
| atomicNotifyNaN | [1–1](proved-atomicNotifyNaN-1.md) | 1 | 2 |
| atomicPause | [1–1](proved-atomicPause-1.md) | 1 | 2 |
| atomicPauseConstructor | [1–1](proved-atomicPauseConstructor-1.md) | 1 | 2 |
| atomicPermit | [1–2](proved-atomicPermit-1.md) | 2 | 4 |
| atomicReject | [1–9](proved-atomicReject-1.md) | 9 | 18 |
| atomicRetry | [1–4](proved-atomicRetry-1.md) | 4 | 8 |
| atomicStoreViews | [1–2](proved-atomicStoreViews-1.md) | 2 | 4 |
| atomicViews | [1–16](proved-atomicViews-1.md) | 16 | 32 |
| atomicWaitGate | [1–35](proved-atomicWaitGate-1.md) | 35 | 70 |
| atomicWaitReceiver | [1–17](proved-atomicWaitReceiver-1.md) | 17 | 34 |
| atomicWaitReceiverDetach | [1–6](proved-atomicWaitReceiverDetach-1.md) | 6 | 12 |
| atomicsMetadata | [1–3](proved-atomicsMetadata-1.md) | 3 | 6 |
| awaitName | [1–6](proved-awaitName-1.md) | 6 | 12 |
| bigIntConversion | [1–16](proved-bigIntConversion-1.md) | 16 | 32 |
| bigIntMethod | [1–12](proved-bigIntMethod-1.md) | 12 | 24 |
| bigIntMethodRealm | [1–1](proved-bigIntMethodRealm-1.md) | 1 | 2 |
| bigIntWidth | [1–20](proved-bigIntWidth-1.md) | 20 | 40 |
| binary | [1–400](proved-binary-1.md) | 400 | 800 |
| binary | [401–638](proved-binary-2.md) | 238 | 476 |
| binaryEffects | [1–19](proved-binaryEffects-1.md) | 19 | 38 |
| binarySloppy | [1–21](proved-binarySloppy-1.md) | 21 | 21 |
| binding | [1–400](proved-binding-1.md) | 400 | 800 |
| binding | [401–800](proved-binding-2.md) | 400 | 800 |
| binding | [801–1,200](proved-binding-3.md) | 400 | 800 |
| binding | [1,201–1,600](proved-binding-4.md) | 400 | 800 |
| binding | [1,601–2,000](proved-binding-5.md) | 400 | 800 |
| binding | [2,001–2,400](proved-binding-6.md) | 400 | 800 |
| binding | [2,401–2,800](proved-binding-7.md) | 400 | 800 |
| binding | [2,801–3,200](proved-binding-8.md) | 400 | 800 |
| binding | [3,201–3,600](proved-binding-9.md) | 400 | 800 |
| binding | [3,601–4,000](proved-binding-10.md) | 400 | 800 |
| binding | [4,001–4,234](proved-binding-11.md) | 234 | 468 |
| bindingCompare | [1–56](proved-bindingCompare-1.md) | 56 | 112 |
| bindingProperties | [1–168](proved-bindingProperties-1.md) | 168 | 336 |
| bindings | [1–400](proved-bindings-1.md) | 400 | 791 |
| bindings | [401–800](proved-bindings-2.md) | 400 | 786 |
| bindings | [801–1,200](proved-bindings-3.md) | 400 | 792 |
| bindings | [1,201–1,326](proved-bindings-4.md) | 126 | 230 |
| blockAbrupt | [1–2](proved-blockAbrupt-1.md) | 2 | 4 |
| blockBindings | [1–17](proved-blockBindings-1.md) | 17 | 34 |
| blockKeys | [1–3](proved-blockKeys-1.md) | 3 | 6 |
| blockLeave | [1–14](proved-blockLeave-1.md) | 14 | 28 |
| blockMissing | [1–1](proved-blockMissing-1.md) | 1 | 2 |
| blockRedeclare | [1–6](proved-blockRedeclare-1.md) | 6 | 12 |
| blocks | [1–310](proved-blocks-1.md) | 310 | 596 |
| boundDispatch | [1–4](proved-boundDispatch-1.md) | 4 | 8 |
| boundIntrinsic | [1–6](proved-boundIntrinsic-1.md) | 6 | 12 |
| boundInvocation | [1–29](proved-boundInvocation-1.md) | 29 | 58 |
| boundMetadata | [1–5](proved-boundMetadata-1.md) | 5 | 10 |
| boundMetadataHelper | [1–4](proved-boundMetadataHelper-1.md) | 4 | 8 |
| boundNewTarget | [1–4](proved-boundNewTarget-1.md) | 4 | 8 |
| boundSurface | [1–25](proved-boundSurface-1.md) | 25 | 50 |
| boxedMethod | [1–26](proved-boxedMethod-1.md) | 26 | 52 |
| branchSyntax | [1–1](proved-branchSyntax-1.md) | 1 | 2 |
| branchSyntaxEval | [1–1](proved-branchSyntaxEval-1.md) | 1 | 2 |
| branchValue | [1–14](proved-branchValue-1.md) | 14 | 28 |
| bufferAttempt | [1–28](proved-bufferAttempt-1.md) | 28 | 56 |
| bufferAttemptDetach | [1–4](proved-bufferAttemptDetach-1.md) | 4 | 8 |
| bufferBuild | [1–30](proved-bufferBuild-1.md) | 30 | 60 |
| bufferIndex | [1–2](proved-bufferIndex-1.md) | 2 | 4 |
| bufferMeta | [1–1](proved-bufferMeta-1.md) | 1 | 2 |
| bufferMetaProperties | [1–2](proved-bufferMetaProperties-1.md) | 2 | 4 |
| bufferMove | [1–24](proved-bufferMove-1.md) | 24 | 48 |
| bufferResize | [1–7](proved-bufferResize-1.md) | 7 | 14 |
| bufferSlice | [1–33](proved-bufferSlice-1.md) | 33 | 66 |
| bufferSlots | [1–44](proved-bufferSlots-1.md) | 44 | 88 |
| bufferSlotsDetach | [1–5](proved-bufferSlotsDetach-1.md) | 5 | 10 |
| bufferSpecies | [1–22](proved-bufferSpecies-1.md) | 22 | 44 |
| bufferTarget | [1–8](proved-bufferTarget-1.md) | 8 | 16 |
| bufferTargetEmpty | [1–2](proved-bufferTargetEmpty-1.md) | 2 | 4 |
| bufferUnbound | [1–3](proved-bufferUnbound-1.md) | 3 | 6 |
| bufferView | [1–8](proved-bufferView-1.md) | 8 | 16 |
| bufferViewTyped | [1–5](proved-bufferViewTyped-1.md) | 5 | 10 |
| callActivation | [1–7](proved-callActivation-1.md) | 7 | 14 |
| callActivationSloppy | [1–4](proved-callActivationSloppy-1.md) | 4 | 4 |
| callActivationStrict | [1–1](proved-callActivationStrict-1.md) | 1 | 1 |
| callActual | [1–4](proved-callActual-1.md) | 4 | 8 |
| callBaseSloppy | [1–1](proved-callBaseSloppy-1.md) | 1 | 1 |
| callCapture | [1–4](proved-callCapture-1.md) | 4 | 8 |
| callInvalid | [1–22](proved-callInvalid-1.md) | 22 | 44 |
| callMember | [1–7](proved-callMember-1.md) | 7 | 14 |
| callMemberSloppy | [1–1](proved-callMemberSloppy-1.md) | 1 | 1 |
| callOrder | [1–3](proved-callOrder-1.md) | 3 | 6 |
| callOrderSloppy | [1–2](proved-callOrderSloppy-1.md) | 2 | 2 |
| callTarget | [1–8](proved-callTarget-1.md) | 8 | 16 |
| callbackBranch | [1–315](proved-callbackBranch-1.md) | 315 | 630 |
| callerLegacy | [1–16](proved-callerLegacy-1.md) | 16 | 16 |
| callerLegacyDynamic | [1–5](proved-callerLegacyDynamic-1.md) | 5 | 5 |
| callerPolicy | [1–47](proved-callerPolicy-1.md) | 47 | 47 |
| callerPolicyDynamic | [1–6](proved-callerPolicyDynamic-1.md) | 6 | 6 |
| callerPolicyStrict | [1–2](proved-callerPolicyStrict-1.md) | 2 | 2 |
| chainCall | [1–1](proved-chainCall-1.md) | 1 | 2 |
| chainEval | [1–1](proved-chainEval-1.md) | 1 | 2 |
| chainFlow | [1–5](proved-chainFlow-1.md) | 5 | 10 |
| chainKey | [1–3](proved-chainKey-1.md) | 3 | 6 |
| chainMember | [1–1](proved-chainMember-1.md) | 1 | 2 |
| chainOperand | [1–2](proved-chainOperand-1.md) | 2 | 4 |
| chainReceiver | [1–2](proved-chainReceiver-1.md) | 2 | 4 |
| classAccessorKeys | [1–10](proved-classAccessorKeys-1.md) | 10 | 20 |
| classArray | [1–2](proved-classArray-1.md) | 2 | 4 |
| classArrayCompare | [1–2](proved-classArrayCompare-1.md) | 2 | 4 |
| classAsi | [1–8](proved-classAsi-1.md) | 8 | 16 |
| classBindings | [1–25](proved-classBindings-1.md) | 25 | 50 |
| classBound | [1–1](proved-classBound-1.md) | 1 | 2 |
| classBoxed | [1–4](proved-classBoxed-1.md) | 4 | 8 |
| classBoxedProperties | [1–1](proved-classBoxedProperties-1.md) | 1 | 2 |
| classCaptureArgs | [1–2](proved-classCaptureArgs-1.md) | 2 | 4 |
| classComputed | [1–400](proved-classComputed-1.md) | 400 | 800 |
| classComputed | [401–525](proved-classComputed-2.md) | 125 | 250 |
| classDefault | [1–11](proved-classDefault-1.md) | 11 | 22 |
| classDescriptor | [1–3](proved-classDescriptor-1.md) | 3 | 6 |
| classDescriptorProperties | [1–2](proved-classDescriptorProperties-1.md) | 2 | 4 |
| classDynamic | [1–3](proved-classDynamic-1.md) | 3 | 6 |
| classDynamicProperties | [1–5](proved-classDynamicProperties-1.md) | 5 | 10 |
| classElements | [1–64](proved-classElements-1.md) | 64 | 128 |
| classEntry | [1–3](proved-classEntry-1.md) | 3 | 6 |
| classErrors | [1–400](proved-classErrors-1.md) | 400 | 800 |
| classErrors | [401–523](proved-classErrors-2.md) | 123 | 246 |
| classEval | [1–164](proved-classEval-1.md) | 164 | 320 |
| classExtends | [1–13](proved-classExtends-1.md) | 13 | 26 |
| classFactory | [1–28](proved-classFactory-1.md) | 28 | 42 |
| classFactoryRealm | [1–10](proved-classFactoryRealm-1.md) | 10 | 13 |
| classFieldKeys | [1–4](proved-classFieldKeys-1.md) | 4 | 8 |
| classFieldKeysLog | [1–4](proved-classFieldKeysLog-1.md) | 4 | 8 |
| classFieldTrap | [1–1](proved-classFieldTrap-1.md) | 1 | 2 |
| classFieldTrapLog | [1–1](proved-classFieldTrapLog-1.md) | 1 | 2 |
| classFieldTrapStrict | [1–1](proved-classFieldTrapStrict-1.md) | 1 | 1 |
| classFieldValue | [1–14](proved-classFieldValue-1.md) | 14 | 28 |
| classForbidden | [1–50](proved-classForbidden-1.md) | 50 | 50 |
| classForwardArgs | [1–1](proved-classForwardArgs-1.md) | 1 | 2 |
| classFresh | [1–36](proved-classFresh-1.md) | 36 | 72 |
| classGrammar | [1–38](proved-classGrammar-1.md) | 38 | 76 |
| classGrammarProperties | [1–6](proved-classGrammarProperties-1.md) | 6 | 12 |
| classInnerName | [1–3](proved-classInnerName-1.md) | 3 | 6 |
| classLabels | [1–1](proved-classLabels-1.md) | 1 | 2 |
| classNative | [1–4](proved-classNative-1.md) | 4 | 8 |
| classNativeTyped | [1–2](proved-classNativeTyped-1.md) | 2 | 4 |
| classOverride | [1–5](proved-classOverride-1.md) | 5 | 10 |
| classPoison | [1–3](proved-classPoison-1.md) | 3 | 6 |
| classPrivateBase | [1–2](proved-classPrivateBase-1.md) | 2 | 4 |
| classPrivateEval | [1–20](proved-classPrivateEval-1.md) | 20 | 40 |
| classPrivateFields | [1–9](proved-classPrivateFields-1.md) | 9 | 18 |
| classPrivateMembers | [1–9](proved-classPrivateMembers-1.md) | 9 | 18 |
| classPrivateOrder | [1–9](proved-classPrivateOrder-1.md) | 9 | 18 |
| classPrivateShared | [1–18](proved-classPrivateShared-1.md) | 18 | 36 |
| classPromise | [1–1](proved-classPromise-1.md) | 1 | 2 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–638](proved-classProperties-2.md) | 238 | 476 |
| classRegExp | [1–1](proved-classRegExp-1.md) | 1 | 2 |
| classRegExpProperties | [1–1](proved-classRegExpProperties-1.md) | 1 | 2 |
| classReturn | [1–24](proved-classReturn-1.md) | 24 | 48 |
| classSchedule | [1–4](proved-classSchedule-1.md) | 4 | 8 |
| classScheduleProperties | [1–10](proved-classScheduleProperties-1.md) | 10 | 20 |
| classSets | [1–108](proved-classSets-1.md) | 108 | 216 |
| classShape | [1–12](proved-classShape-1.md) | 12 | 24 |
| classSpecial | [1–8](proved-classSpecial-1.md) | 8 | 16 |
| classSpecialProperties | [1–4](proved-classSpecialProperties-1.md) | 4 | 8 |
| classStamp | [1–33](proved-classStamp-1.md) | 33 | 66 |
| classStampLog | [1–3](proved-classStampLog-1.md) | 3 | 6 |
| classStatic | [1–9](proved-classStatic-1.md) | 9 | 18 |
| classStaticOrder | [1–2](proved-classStaticOrder-1.md) | 2 | 4 |
| classSuper | [1–8](proved-classSuper-1.md) | 8 | 16 |
| classes | [1–172](proved-classes-1.md) | 172 | 344 |
| classicFor | [1–21](proved-classicFor-1.md) | 21 | 42 |
| classicForCells | [1–4](proved-classicForCells-1.md) | 4 | 8 |
| classicForCellsEval | [1–2](proved-classicForCellsEval-1.md) | 2 | 2 |
| classicForContinue | [1–2](proved-classicForContinue-1.md) | 2 | 4 |
| classicForCount | [1–3](proved-classicForCount-1.md) | 3 | 6 |
| classicForDeep | [1–2](proved-classicForDeep-1.md) | 2 | 4 |
| classicForDeepSloppy | [1–2](proved-classicForDeepSloppy-1.md) | 2 | 2 |
| classicForEmpty | [1–2](proved-classicForEmpty-1.md) | 2 | 4 |
| classicForEval | [1–2](proved-classicForEval-1.md) | 2 | 4 |
| classicForInEval | [1–1](proved-classicForInEval-1.md) | 1 | 2 |
| classicForLabel | [1–8](proved-classicForLabel-1.md) | 8 | 16 |
| classicForLet | [1–5](proved-classicForLet-1.md) | 5 | 5 |
| classicForTrap | [1–6](proved-classicForTrap-1.md) | 6 | 12 |
| classicForUpdate | [1–5](proved-classicForUpdate-1.md) | 5 | 10 |
| commentBinding | [1–2](proved-commentBinding-1.md) | 2 | 4 |
| commentUnits | [1–1](proved-commentUnits-1.md) | 1 | 2 |
| commentUnitsHex | [1–1](proved-commentUnitsHex-1.md) | 1 | 2 |
| completionDeclarations | [1–8](proved-completionDeclarations-1.md) | 8 | 16 |
| completionFlow | [1–65](proved-completionFlow-1.md) | 65 | 130 |
| completionFlowSloppy | [1–2](proved-completionFlowSloppy-1.md) | 2 | 2 |
| completionUsingDraft | [1–1](proved-completionUsingDraft-1.md) | 1 | 2 |
| compound | [1–210](proved-compound-1.md) | 210 | 420 |
| compoundAccess | [1–36](proved-compoundAccess-1.md) | 36 | 72 |
| compoundEnv | [1–22](proved-compoundEnv-1.md) | 22 | 22 |
| compoundMissing | [1–34](proved-compoundMissing-1.md) | 34 | 68 |
| compoundMissingStrict | [1–3](proved-compoundMissingStrict-1.md) | 3 | 3 |
| compoundName | [1–9](proved-compoundName-1.md) | 9 | 18 |
| compoundPrivate | [1–67](proved-compoundPrivate-1.md) | 67 | 134 |
| compoundWrite | [1–48](proved-compoundWrite-1.md) | 48 | 48 |
| computedAbrupt | [1–29](proved-computedAbrupt-1.md) | 29 | 58 |
| computedAccess | [1–8](proved-computedAccess-1.md) | 8 | 16 |
| computedAsync | [1–9](proved-computedAsync-1.md) | 9 | 18 |
| computedCoerce | [1–4](proved-computedCoerce-1.md) | 4 | 8 |
| computedDecimal | [1–19](proved-computedDecimal-1.md) | 19 | 38 |
| computedHome | [1–3](proved-computedHome-1.md) | 3 | 6 |
| computedNumeric | [1–1](proved-computedNumeric-1.md) | 1 | 2 |
| computedOrder | [1–17](proved-computedOrder-1.md) | 17 | 34 |
| computedPower | [1–18](proved-computedPower-1.md) | 18 | 36 |
| computedReserved | [1–15](proved-computedReserved-1.md) | 15 | 30 |
| computedYield | [1–9](proved-computedYield-1.md) | 9 | 18 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| control | [1–196](proved-control-1.md) | 196 | 384 |
| copy | [1–36](proved-copy-1.md) | 36 | 72 |
| copyCompare | [1–3](proved-copyCompare-1.md) | 3 | 6 |
| copyProperty | [1–12](proved-copyProperty-1.md) | 12 | 24 |
| dataViewAccess | [1–10](proved-dataViewAccess-1.md) | 10 | 20 |
| dataViewAccessProperties | [1–11](proved-dataViewAccessProperties-1.md) | 11 | 22 |
| dataViewBrand | [1–48](proved-dataViewBrand-1.md) | 48 | 96 |
| dataViewBytes | [1–90](proved-dataViewBytes-1.md) | 90 | 180 |
| dataViewConstruct | [1–11](proved-dataViewConstruct-1.md) | 11 | 22 |
| dataViewConstructDetach | [1–1](proved-dataViewConstructDetach-1.md) | 1 | 2 |
| dataViewConversion | [1–10](proved-dataViewConversion-1.md) | 10 | 20 |
| dataViewDetach | [1–74](proved-dataViewDetach-1.md) | 74 | 148 |
| dataViewDirect | [1–42](proved-dataViewDirect-1.md) | 42 | 84 |
| dataViewHelpers | [1–1](proved-dataViewHelpers-1.md) | 1 | 2 |
| dataViewHelpersDetach | [1–1](proved-dataViewHelpersDetach-1.md) | 1 | 2 |
| dataViewHelpersProperty | [1–2](proved-dataViewHelpersProperty-1.md) | 2 | 4 |
| dataViewPrimitive | [1–2](proved-dataViewPrimitive-1.md) | 2 | 4 |
| dataViewRange | [1–140](proved-dataViewRange-1.md) | 140 | 280 |
| dataViewResize | [1–22](proved-dataViewResize-1.md) | 22 | 44 |
| dataViewShared | [1–9](proved-dataViewShared-1.md) | 9 | 18 |
| dateAppearance | [1–24](proved-dateAppearance-1.md) | 24 | 48 |
| dateArgumentBypass | [1–1](proved-dateArgumentBypass-1.md) | 1 | 2 |
| dateArgumentLog | [1–2](proved-dateArgumentLog-1.md) | 2 | 4 |
| dateArgumentObject | [1–2](proved-dateArgumentObject-1.md) | 2 | 4 |
| dateArgumentThrow | [1–3](proved-dateArgumentThrow-1.md) | 3 | 6 |
| dateBoolean | [1–1](proved-dateBoolean-1.md) | 1 | 2 |
| dateBrand | [1–52](proved-dateBrand-1.md) | 52 | 104 |
| dateCallType | [1–1](proved-dateCallType-1.md) | 1 | 2 |
| dateCarryOverflow | [1–1](proved-dateCarryOverflow-1.md) | 1 | 2 |
| dateClip | [1–8](proved-dateClip-1.md) | 8 | 16 |
| dateCoercion | [1–3](proved-dateCoercion-1.md) | 3 | 6 |
| dateConstantUse | [1–4](proved-dateConstantUse-1.md) | 4 | 8 |
| dateCopy | [1–1](proved-dateCopy-1.md) | 1 | 2 |
| dateDefaultRows | [1–1](proved-dateDefaultRows-1.md) | 1 | 2 |
| dateDisplayInvalid | [1–4](proved-dateDisplayInvalid-1.md) | 4 | 8 |
| dateDisplayYear | [1–2](proved-dateDisplayYear-1.md) | 2 | 4 |
| dateDisplayYearZone | [1–1](proved-dateDisplayYearZone-1.md) | 1 | 2 |
| dateEnglish | [1–2](proved-dateEnglish-1.md) | 2 | 4 |
| dateFailure | [1–17](proved-dateFailure-1.md) | 17 | 34 |
| dateFieldLog | [1–2](proved-dateFieldLog-1.md) | 2 | 4 |
| dateFieldStop | [1–2](proved-dateFieldStop-1.md) | 2 | 4 |
| dateFieldThrow | [1–2](proved-dateFieldThrow-1.md) | 2 | 4 |
| dateForward | [1–5](proved-dateForward-1.md) | 5 | 10 |
| dateFractionWrite | [1–1](proved-dateFractionWrite-1.md) | 1 | 2 |
| dateGetter | [1–36](proved-dateGetter-1.md) | 36 | 72 |
| dateHint | [1–12](proved-dateHint-1.md) | 12 | 24 |
| dateHintMutable | [1–1](proved-dateHintMutable-1.md) | 1 | 2 |
| dateHintReject | [1–2](proved-dateHintReject-1.md) | 2 | 4 |
| dateISO | [1–8](proved-dateISO-1.md) | 8 | 16 |
| dateISOEdge | [1–1](proved-dateISOEdge-1.md) | 1 | 2 |
| dateInheritedProperty | [1–1](proved-dateInheritedProperty-1.md) | 1 | 2 |
| dateInvalidISO | [1–1](proved-dateInvalidISO-1.md) | 1 | 2 |
| dateInvalidLimit | [1–1](proved-dateInvalidLimit-1.md) | 1 | 2 |
| dateJSONAbrupt | [1–2](proved-dateJSONAbrupt-1.md) | 2 | 4 |
| dateJSONBox | [1–2](proved-dateJSONBox-1.md) | 2 | 4 |
| dateJSONResult | [1–1](proved-dateJSONResult-1.md) | 1 | 2 |
| dateJSONSequence | [1–1](proved-dateJSONSequence-1.md) | 1 | 2 |
| dateJSONTrack | [1–3](proved-dateJSONTrack-1.md) | 3 | 6 |
| dateLocalISO | [1–1](proved-dateLocalISO-1.md) | 1 | 2 |
| dateMidnight | [1–1](proved-dateMidnight-1.md) | 1 | 2 |
| dateMutation | [1–28](proved-dateMutation-1.md) | 28 | 56 |
| dateNoSlot | [1–6](proved-dateNoSlot-1.md) | 6 | 12 |
| dateObjectIdentity | [1–1](proved-dateObjectIdentity-1.md) | 1 | 2 |
| dateOffsetGrid | [1–8](proved-dateOffsetGrid-1.md) | 8 | 16 |
| dateOrder | [1–4](proved-dateOrder-1.md) | 4 | 8 |
| dateOrderArray | [1–8](proved-dateOrderArray-1.md) | 8 | 16 |
| dateParseLimit | [1–1](proved-dateParseLimit-1.md) | 1 | 2 |
| datePattern | [1–2](proved-datePattern-1.md) | 2 | 4 |
| datePatternZone | [1–2](proved-datePatternZone-1.md) | 2 | 4 |
| datePeerCopy | [1–1](proved-datePeerCopy-1.md) | 1 | 2 |
| datePoison | [1–7](proved-datePoison-1.md) | 7 | 14 |
| datePrecision | [1–3](proved-datePrecision-1.md) | 3 | 6 |
| datePrototypeRoot | [1–1](proved-datePrototypeRoot-1.md) | 1 | 2 |
| dateReduced | [1–2](proved-dateReduced-1.md) | 2 | 4 |
| dateRelative | [1–6](proved-dateRelative-1.md) | 6 | 12 |
| dateRoundTrip | [1–1](proved-dateRoundTrip-1.md) | 1 | 2 |
| dateSetGrid | [1–15](proved-dateSetGrid-1.md) | 15 | 30 |
| dateSetter | [1–33](proved-dateSetter-1.md) | 33 | 66 |
| dateSetterEffects | [1–1](proved-dateSetterEffects-1.md) | 1 | 2 |
| dateStatics | [1–6](proved-dateStatics-1.md) | 6 | 12 |
| dateSubclass | [1–1](proved-dateSubclass-1.md) | 1 | 2 |
| dateTextBrand | [1–1](proved-dateTextBrand-1.md) | 1 | 2 |
| dateTimeClipValue | [1–3](proved-dateTimeClipValue-1.md) | 3 | 6 |
| dateUnbound | [1–2](proved-dateUnbound-1.md) | 2 | 4 |
| dateUtc | [1–10](proved-dateUtc-1.md) | 10 | 20 |
| dateValue | [1–17](proved-dateValue-1.md) | 17 | 34 |
| dateWrappedText | [1–1](proved-dateWrappedText-1.md) | 1 | 2 |
| dateYearZero | [1–2](proved-dateYearZero-1.md) | 2 | 4 |
| defaults | [1–117](proved-defaults-1.md) | 117 | 234 |
| deleteArgs | [1–1](proved-deleteArgs-1.md) | 1 | 2 |
| deleteArgsSloppy | [1–3](proved-deleteArgsSloppy-1.md) | 3 | 3 |
| deleteFinal | [1–1](proved-deleteFinal-1.md) | 1 | 2 |
| deleteFinalStrict | [1–2](proved-deleteFinalStrict-1.md) | 2 | 2 |
| deleteOrdinary | [1–7](proved-deleteOrdinary-1.md) | 7 | 14 |
| deleteOrdinarySloppy | [1–12](proved-deleteOrdinarySloppy-1.md) | 12 | 12 |
| deleteOrdinaryStrict | [1–2](proved-deleteOrdinaryStrict-1.md) | 2 | 2 |
| deleteReference | [1–9](proved-deleteReference-1.md) | 9 | 18 |
| deleteScript | [1–13](proved-deleteScript-1.md) | 13 | 26 |
| deleteScriptSloppy | [1–10](proved-deleteScriptSloppy-1.md) | 10 | 10 |
| derivedReturn | [1–1](proved-derivedReturn-1.md) | 1 | 2 |
| derivedThis | [1–3](proved-derivedThis-1.md) | 3 | 6 |
| descriptor | [1–400](proved-descriptor-1.md) | 400 | 800 |
| descriptor | [401–800](proved-descriptor-2.md) | 400 | 800 |
| descriptor | [801–1,197](proved-descriptor-3.md) | 397 | 778 |
| descriptorBag | [1–21](proved-descriptorBag-1.md) | 21 | 42 |
| descriptorBagArguments | [1–2](proved-descriptorBagArguments-1.md) | 2 | 4 |
| descriptorBagArgumentsHelper | [1–1](proved-descriptorBagArgumentsHelper-1.md) | 1 | 2 |
| descriptorCallbacks | [1–9](proved-descriptorCallbacks-1.md) | 9 | 18 |
| descriptorCapture | [1–3](proved-descriptorCapture-1.md) | 3 | 6 |
| descriptorCaptureHelper | [1–2](proved-descriptorCaptureHelper-1.md) | 2 | 4 |
| descriptorDiagnostic | [1–4](proved-descriptorDiagnostic-1.md) | 4 | 8 |
| descriptorFactory | [1–19](proved-descriptorFactory-1.md) | 19 | 38 |
| descriptorFactoryHelper | [1–1](proved-descriptorFactoryHelper-1.md) | 1 | 2 |
| descriptorFlow | [1–18](proved-descriptorFlow-1.md) | 18 | 36 |
| descriptorFlowHelper | [1–14](proved-descriptorFlowHelper-1.md) | 14 | 28 |
| descriptorGlobalSlot | [1–1](proved-descriptorGlobalSlot-1.md) | 1 | 2 |
| descriptorGlobalSlotHelper | [1–2](proved-descriptorGlobalSlotHelper-1.md) | 2 | 4 |
| descriptorHidden | [1–12](proved-descriptorHidden-1.md) | 12 | 24 |
| descriptorIntrinsicSlot | [1–4](proved-descriptorIntrinsicSlot-1.md) | 4 | 8 |
| descriptorIntrinsicSlotHelper | [1–2](proved-descriptorIntrinsicSlotHelper-1.md) | 2 | 4 |
| descriptorLine | [1–15](proved-descriptorLine-1.md) | 15 | 30 |
| descriptorMirror | [1–20](proved-descriptorMirror-1.md) | 20 | 40 |
| descriptorProperties | [1–400](proved-descriptorProperties-1.md) | 400 | 798 |
| descriptorProperties | [401–578](proved-descriptorProperties-2.md) | 178 | 356 |
| descriptorReceiver | [1–26](proved-descriptorReceiver-1.md) | 26 | 52 |
| descriptorReceiverHelper | [1–2](proved-descriptorReceiverHelper-1.md) | 2 | 4 |
| descriptorRecoveryHelper | [1–43](proved-descriptorRecoveryHelper-1.md) | 43 | 86 |
| descriptorRepeat | [1–2](proved-descriptorRepeat-1.md) | 2 | 4 |
| descriptorSetter | [1–3](proved-descriptorSetter-1.md) | 3 | 6 |
| descriptorSnapshotHelper | [1–9](proved-descriptorSnapshotHelper-1.md) | 9 | 18 |
| descriptorSymbol | [1–4](proved-descriptorSymbol-1.md) | 4 | 6 |
| descriptorView | [1–106](proved-descriptorView-1.md) | 106 | 212 |
| descriptorViewHelper | [1–4](proved-descriptorViewHelper-1.md) | 4 | 8 |
| directConstructors | [1–4](proved-directConstructors-1.md) | 4 | 8 |
| directive | [1–24](proved-directive-1.md) | 24 | 24 |
| directiveEval | [1–8](proved-directiveEval-1.md) | 8 | 8 |
| directiveWrite | [1–17](proved-directiveWrite-1.md) | 17 | 17 |
| documentFormHook | [1–1](proved-documentFormHook-1.md) | 1 | 2 |
| dynamicArgumentAbrupt | [1–1](proved-dynamicArgumentAbrupt-1.md) | 1 | 2 |
| dynamicClosure | [1–10](proved-dynamicClosure-1.md) | 10 | 20 |
| dynamicConstruction | [1–4](proved-dynamicConstruction-1.md) | 4 | 8 |
| dynamicDormant | [1–40](proved-dynamicDormant-1.md) | 40 | 80 |
| dynamicFormals | [1–14](proved-dynamicFormals-1.md) | 14 | 19 |
| dynamicFresh | [1–1](proved-dynamicFresh-1.md) | 1 | 2 |
| dynamicFunction | [1–34](proved-dynamicFunction-1.md) | 34 | 68 |
| dynamicIntrinsic | [1–1](proved-dynamicIntrinsic-1.md) | 1 | 2 |
| dynamicInvoke | [1–2](proved-dynamicInvoke-1.md) | 2 | 4 |
| dynamicLeaf | [1–27](proved-dynamicLeaf-1.md) | 27 | 54 |
| dynamicLeafSloppy | [1–6](proved-dynamicLeafSloppy-1.md) | 6 | 6 |
| dynamicLength | [1–9](proved-dynamicLength-1.md) | 9 | 18 |
| dynamicLengthHelper | [1–5](proved-dynamicLengthHelper-1.md) | 5 | 10 |
| dynamicLookup | [1–6](proved-dynamicLookup-1.md) | 6 | 12 |
| dynamicMetadata | [1–4](proved-dynamicMetadata-1.md) | 4 | 8 |
| dynamicMetadataHelper | [1–1](proved-dynamicMetadataHelper-1.md) | 1 | 2 |
| dynamicOptionAbrupt | [1–2](proved-dynamicOptionAbrupt-1.md) | 2 | 4 |
| dynamicOptionOrder | [1–1](proved-dynamicOptionOrder-1.md) | 1 | 2 |
| dynamicSourceClosure | [1–4](proved-dynamicSourceClosure-1.md) | 4 | 8 |
| dynamicSourceDormant | [1–16](proved-dynamicSourceDormant-1.md) | 16 | 32 |
| dynamicSourceObject | [1–18](proved-dynamicSourceObject-1.md) | 18 | 36 |
| dynamicSourceObjectSloppy | [1–4](proved-dynamicSourceObjectSloppy-1.md) | 4 | 4 |
| dynamicYieldStar | [1–1](proved-dynamicYieldStar-1.md) | 1 | 2 |
| editionMetadata | [1–25](proved-editionMetadata-1.md) | 25 | 50 |
| emojiSets | [1–8](proved-emojiSets-1.md) | 8 | 16 |
| emojiSetsNew | [1–5](proved-emojiSetsNew-1.md) | 5 | 10 |
| entryArray | [1–9](proved-entryArray-1.md) | 9 | 18 |
| entryArrayCompare | [1–1](proved-entryArrayCompare-1.md) | 1 | 2 |
| entryArrayHelper | [1–1](proved-entryArrayHelper-1.md) | 1 | 2 |
| entryFailure | [1–9](proved-entryFailure-1.md) | 9 | 18 |
| entrySequence | [1–1](proved-entrySequence-1.md) | 1 | 2 |
| entrySequenceCompare | [1–1](proved-entrySequenceCompare-1.md) | 1 | 2 |
| enumerate | [1–55](proved-enumerate-1.md) | 55 | 110 |
| enumerateArguments | [1–2](proved-enumerateArguments-1.md) | 2 | 4 |
| enumerateCompare | [1–21](proved-enumerateCompare-1.md) | 21 | 42 |
| enumerateGlobalMap | [1–1](proved-enumerateGlobalMap-1.md) | 1 | 2 |
| enumerateIntrinsic | [1–2](proved-enumerateIntrinsic-1.md) | 2 | 4 |
| enumerateIntrinsicIndex | [1–1](proved-enumerateIntrinsicIndex-1.md) | 1 | 2 |
| enumerateOrderMap | [1–1](proved-enumerateOrderMap-1.md) | 1 | 2 |
| enumerateOwn | [1–3](proved-enumerateOwn-1.md) | 3 | 6 |
| enumerateOwnFlag | [1–2](proved-enumerateOwnFlag-1.md) | 2 | 4 |
| enumerateProxy | [1–12](proved-enumerateProxy-1.md) | 12 | 24 |
| enumerateTrapKeys | [1–1](proved-enumerateTrapKeys-1.md) | 1 | 2 |
| enumerateTrapMap | [1–1](proved-enumerateTrapMap-1.md) | 1 | 2 |
| enumerateTrapMissing | [1–1](proved-enumerateTrapMissing-1.md) | 1 | 2 |
| enumerateTraps | [1–2](proved-enumerateTraps-1.md) | 2 | 4 |
| enumerateTrapsCompare | [1–1](proved-enumerateTrapsCompare-1.md) | 1 | 2 |
| enumerateValuesRecord | [1–1](proved-enumerateValuesRecord-1.md) | 1 | 2 |
| enumerationIntrinsic | [1–6](proved-enumerationIntrinsic-1.md) | 6 | 12 |
| enumerationIntrinsicDynamic | [1–2](proved-enumerationIntrinsicDynamic-1.md) | 2 | 4 |
| equalityEval | [1–4](proved-equalityEval-1.md) | 4 | 8 |
| equalityHook | [1–6](proved-equalityHook-1.md) | 6 | 12 |
| equalityIdentity | [1–6](proved-equalityIdentity-1.md) | 6 | 12 |
| equalityThrow | [1–4](proved-equalityThrow-1.md) | 4 | 8 |
| ermAdopt | [1–1](proved-ermAdopt-1.md) | 1 | 2 |
| ermCombined | [1–1](proved-ermCombined-1.md) | 1 | 2 |
| ermExceptions | [1–1](proved-ermExceptions-1.md) | 1 | 2 |
| ermLocal | [1–5](proved-ermLocal-1.md) | 5 | 10 |
| ermLocalCompare | [1–1](proved-ermLocalCompare-1.md) | 1 | 2 |
| ermStack | [1–2](proved-ermStack-1.md) | 2 | 4 |
| ermSync | [1–2](proved-ermSync-1.md) | 2 | 4 |
| ermUse | [1–1](proved-ermUse-1.md) | 1 | 2 |
| errorAbrupt | [1–9](proved-errorAbrupt-1.md) | 9 | 18 |
| errorCause | [1–3](proved-errorCause-1.md) | 3 | 6 |
| errorCauseNative | [1–2](proved-errorCauseNative-1.md) | 2 | 4 |
| errorCreateCopy | [1–2](proved-errorCreateCopy-1.md) | 2 | 4 |
| errorFamily | [1–47](proved-errorFamily-1.md) | 47 | 94 |
| errorFamilyConstructor | [1–7](proved-errorFamilyConstructor-1.md) | 7 | 14 |
| errorFamilyProperty | [1–35](proved-errorFamilyProperty-1.md) | 35 | 70 |
| errorIdentity | [1–8](proved-errorIdentity-1.md) | 8 | 16 |
| errorIdentityConstructor | [1–1](proved-errorIdentityConstructor-1.md) | 1 | 2 |
| errorIdentityCross | [1–1](proved-errorIdentityCross-1.md) | 1 | 2 |
| errorIdentityDynamic | [1–1](proved-errorIdentityDynamic-1.md) | 1 | 2 |
| errorIntegrity | [1–1](proved-errorIntegrity-1.md) | 1 | 2 |
| errorPrototype | [1–6](proved-errorPrototype-1.md) | 6 | 12 |
| errorPrototypeProperty | [1–2](proved-errorPrototypeProperty-1.md) | 2 | 4 |
| errorReceiverBag | [1–1](proved-errorReceiverBag-1.md) | 1 | 2 |
| errorRender | [1–11](proved-errorRender-1.md) | 11 | 22 |
| errorSequence | [1–3](proved-errorSequence-1.md) | 3 | 6 |
| errorSequenceArray | [1–1](proved-errorSequenceArray-1.md) | 1 | 2 |
| evalArguments | [1–6](proved-evalArguments-1.md) | 6 | 12 |
| evalBuiltin | [1–5](proved-evalBuiltin-1.md) | 5 | 10 |
| evalBuiltinPrivate | [1–1](proved-evalBuiltinPrivate-1.md) | 1 | 2 |
| evalBuiltinProperty | [1–1](proved-evalBuiltinProperty-1.md) | 1 | 2 |
| evalCellsSloppy | [1–6](proved-evalCellsSloppy-1.md) | 6 | 6 |
| evalDefaultSloppy | [1–11](proved-evalDefaultSloppy-1.md) | 11 | 11 |
| evalErrors | [1–31](proved-evalErrors-1.md) | 31 | 32 |
| evalForeignSloppy | [1–1](proved-evalForeignSloppy-1.md) | 1 | 1 |
| evalGlobal | [1–5](proved-evalGlobal-1.md) | 5 | 10 |
| evalGlobalMulti | [1–1](proved-evalGlobalMulti-1.md) | 1 | 2 |
| evalGlobalMultiSloppy | [1–1](proved-evalGlobalMultiSloppy-1.md) | 1 | 1 |
| evalGlobalSloppy | [1–5](proved-evalGlobalSloppy-1.md) | 5 | 5 |
| evalInheritedSloppy | [1–1](proved-evalInheritedSloppy-1.md) | 1 | 1 |
| evalInheritedStrict | [1–1](proved-evalInheritedStrict-1.md) | 1 | 1 |
| evalLexical | [1–12](proved-evalLexical-1.md) | 12 | 24 |
| evalMeta | [1–16](proved-evalMeta-1.md) | 16 | 32 |
| evalOtherRealm | [1–1](proved-evalOtherRealm-1.md) | 1 | 2 |
| evalPreflight | [1–9](proved-evalPreflight-1.md) | 9 | 18 |
| evalPreflightSloppy | [1–4](proved-evalPreflightSloppy-1.md) | 4 | 4 |
| evalPreflightStrict | [1–2](proved-evalPreflightStrict-1.md) | 2 | 2 |
| evalResult | [1–25](proved-evalResult-1.md) | 25 | 50 |
| evalScopes | [1–13](proved-evalScopes-1.md) | 13 | 26 |
| evalScopesSloppy | [1–4](proved-evalScopesSloppy-1.md) | 4 | 4 |
| evalScopesStrict | [1–1](proved-evalScopesStrict-1.md) | 1 | 1 |
| evalSpacing | [1–2](proved-evalSpacing-1.md) | 2 | 4 |
| evalStrictness | [1–4](proved-evalStrictness-1.md) | 4 | 8 |
| evalStrictnessSloppy | [1–3](proved-evalStrictnessSloppy-1.md) | 3 | 3 |
| evalStrictnessStrict | [1–7](proved-evalStrictnessStrict-1.md) | 7 | 7 |
| evalSyntax | [1–11](proved-evalSyntax-1.md) | 11 | 22 |
| evalVisibility | [1–6](proved-evalVisibility-1.md) | 6 | 12 |
| evalVisibilitySloppy | [1–2](proved-evalVisibilitySloppy-1.md) | 2 | 2 |
| evalVisibilityStrict | [1–5](proved-evalVisibilityStrict-1.md) | 5 | 5 |
| expressionEval | [1–2](proved-expressionEval-1.md) | 2 | 4 |
| fieldProperties | [1–142](proved-fieldProperties-1.md) | 142 | 284 |
| forInAccumulate | [1–6](proved-forInAccumulate-1.md) | 6 | 12 |
| forInEval | [1–4](proved-forInEval-1.md) | 4 | 8 |
| forInGuard | [1–4](proved-forInGuard-1.md) | 4 | 8 |
| forInHead | [1–8](proved-forInHead-1.md) | 8 | 16 |
| forInHeadSloppy | [1–5](proved-forInHeadSloppy-1.md) | 5 | 5 |
| forInOrder | [1–5](proved-forInOrder-1.md) | 5 | 10 |
| forInReturn | [1–4](proved-forInReturn-1.md) | 4 | 8 |
| forInScope | [1–10](proved-forInScope-1.md) | 10 | 20 |
| forInScopeEval | [1–1](proved-forInScopeEval-1.md) | 1 | 1 |
| forOfAbrupt | [1–23](proved-forOfAbrupt-1.md) | 23 | 46 |
| forOfArguments | [1–6](proved-forOfArguments-1.md) | 6 | 6 |
| forOfArray | [1–5](proved-forOfArray-1.md) | 5 | 10 |
| forOfAssign | [1–7](proved-forOfAssign-1.md) | 7 | 14 |
| forOfClose | [1–17](proved-forOfClose-1.md) | 17 | 34 |
| forOfLive | [1–14](proved-forOfLive-1.md) | 14 | 28 |
| forOfResize | [1–5](proved-forOfResize-1.md) | 5 | 10 |
| forOfResult | [1–8](proved-forOfResult-1.md) | 8 | 16 |
| forOfScope | [1–13](proved-forOfScope-1.md) | 13 | 26 |
| forOfScopeEval | [1–1](proved-forOfScopeEval-1.md) | 1 | 1 |
| forOfScopeSloppy | [1–3](proved-forOfScopeSloppy-1.md) | 3 | 3 |
| forOfSuspend | [1–8](proved-forOfSuspend-1.md) | 8 | 16 |
| forOfTyped | [1–18](proved-forOfTyped-1.md) | 18 | 36 |
| forOfUsingDraft | [1–2](proved-forOfUsingDraft-1.md) | 2 | 4 |
| forOfValues | [1–6](proved-forOfValues-1.md) | 6 | 12 |
| formalPatterns | [1–17](proved-formalPatterns-1.md) | 17 | 34 |
| forwardArguments | [1–20](proved-forwardArguments-1.md) | 20 | 40 |
| forwardFailure | [1–4](proved-forwardFailure-1.md) | 4 | 8 |
| forwardFailureRealm | [1–2](proved-forwardFailureRealm-1.md) | 2 | 4 |
| forwardReceiver | [1–4](proved-forwardReceiver-1.md) | 4 | 8 |
| forwardReceiverDynamic | [1–22](proved-forwardReceiverDynamic-1.md) | 22 | 44 |
| forwardReceiverDynamicSloppy | [1–2](proved-forwardReceiverDynamicSloppy-1.md) | 2 | 2 |
| forwardReceiverSloppy | [1–8](proved-forwardReceiverSloppy-1.md) | 8 | 8 |
| freshSeal | [1–30](proved-freshSeal-1.md) | 30 | 60 |
| freshSealDynamic | [1–6](proved-freshSealDynamic-1.md) | 6 | 12 |
| functionAccess | [1–13](proved-functionAccess-1.md) | 13 | 26 |
| functionAccessSloppy | [1–14](proved-functionAccessSloppy-1.md) | 14 | 14 |
| functionAccessStrict | [1–9](proved-functionAccessStrict-1.md) | 9 | 9 |
| functionAnonymousBinding | [1–1](proved-functionAnonymousBinding-1.md) | 1 | 2 |
| functionApplyVectors | [1–1](proved-functionApplyVectors-1.md) | 1 | 1 |
| functionBodyConversion | [1–1](proved-functionBodyConversion-1.md) | 1 | 2 |
| functionBoundFactory | [1–1](proved-functionBoundFactory-1.md) | 1 | 2 |
| functionBuiltinConstruct | [1–1](proved-functionBuiltinConstruct-1.md) | 1 | 2 |
| functionBuiltinLength | [1–1](proved-functionBuiltinLength-1.md) | 1 | 1 |
| functionBuiltinPrototype | [1–1](proved-functionBuiltinPrototype-1.md) | 1 | 2 |
| functionCallVectors | [1–1](proved-functionCallVectors-1.md) | 1 | 1 |
| functionCapturedThis | [1–1](proved-functionCapturedThis-1.md) | 1 | 1 |
| functionClassThrow | [1–1](proved-functionClassThrow-1.md) | 1 | 2 |
| functionClassThrowRealm | [1–2](proved-functionClassThrowRealm-1.md) | 2 | 4 |
| functionComputedName | [1–2](proved-functionComputedName-1.md) | 2 | 4 |
| functionConsistency | [1–2](proved-functionConsistency-1.md) | 2 | 4 |
| functionDescriptor | [1–1](proved-functionDescriptor-1.md) | 1 | 2 |
| functionDescriptorDynamic | [1–2](proved-functionDescriptorDynamic-1.md) | 2 | 4 |
| functionEarlyEval | [1–3](proved-functionEarlyEval-1.md) | 3 | 6 |
| functionEarlyEvalSloppy | [1–2](proved-functionEarlyEvalSloppy-1.md) | 2 | 2 |
| functionEvalDeclaration | [1–1](proved-functionEvalDeclaration-1.md) | 1 | 2 |
| functionEvalWithParam | [1–1](proved-functionEvalWithParam-1.md) | 1 | 1 |
| functionFinallyReturn | [1–1](proved-functionFinallyReturn-1.md) | 1 | 2 |
| functionForbidden | [1–25](proved-functionForbidden-1.md) | 25 | 25 |
| functionGate | [1–20](proved-functionGate-1.md) | 20 | 40 |
| functionGateDynamic | [1–6](proved-functionGateDynamic-1.md) | 6 | 12 |
| functionHeritage | [1–1](proved-functionHeritage-1.md) | 1 | 2 |
| functionInstance | [1–8](proved-functionInstance-1.md) | 8 | 16 |
| functionLiteralClosure | [1–3](proved-functionLiteralClosure-1.md) | 3 | 6 |
| functionMembership | [1–1](proved-functionMembership-1.md) | 1 | 2 |
| functionMembershipLoops | [1–1](proved-functionMembershipLoops-1.md) | 1 | 2 |
| functionMetadata | [1–69](proved-functionMetadata-1.md) | 69 | 138 |
| functionNameAssignment | [1–1](proved-functionNameAssignment-1.md) | 1 | 1 |
| functionNameBinding | [1–1](proved-functionNameBinding-1.md) | 1 | 2 |
| functionNameEdits | [1–1](proved-functionNameEdits-1.md) | 1 | 1 |
| functionNameFor | [1–1](proved-functionNameFor-1.md) | 1 | 1 |
| functionNameMethod | [1–1](proved-functionNameMethod-1.md) | 1 | 2 |
| functionNameProperty | [1–1](proved-functionNameProperty-1.md) | 1 | 2 |
| functionOrigin1 | [1–1](proved-functionOrigin1-1.md) | 1 | 2 |
| functionOrigin2 | [1–2](proved-functionOrigin2-1.md) | 2 | 4 |
| functionOrigin3 | [1–2](proved-functionOrigin3-1.md) | 2 | 4 |
| functionOrigin4 | [1–2](proved-functionOrigin4-1.md) | 2 | 4 |
| functionParameterCuts | [1–1](proved-functionParameterCuts-1.md) | 1 | 2 |
| functionProtoFields | [1–1](proved-functionProtoFields-1.md) | 1 | 2 |
| functionProxyMetadata | [1–1](proved-functionProxyMetadata-1.md) | 1 | 2 |
| functionProxyThrow | [1–1](proved-functionProxyThrow-1.md) | 1 | 2 |
| functionProxyThrowRealm | [1–1](proved-functionProxyThrowRealm-1.md) | 1 | 2 |
| functionQueuedSearch | [1–1](proved-functionQueuedSearch-1.md) | 1 | 2 |
| functionRestNames | [1–1](proved-functionRestNames-1.md) | 1 | 1 |
| functionScriptLength | [1–1](proved-functionScriptLength-1.md) | 1 | 1 |
| functionSpreadPrimitive | [1–1](proved-functionSpreadPrimitive-1.md) | 1 | 2 |
| functionStaticName | [1–1](proved-functionStaticName-1.md) | 1 | 2 |
| functionStrictCaller | [1–1](proved-functionStrictCaller-1.md) | 1 | 2 |
| functionThisRealm | [1–2](proved-functionThisRealm-1.md) | 2 | 4 |
| functionThisStrict | [1–6](proved-functionThisStrict-1.md) | 6 | 6 |
| functions | [1–274](proved-functions-1.md) | 274 | 475 |
| generatorArity | [1–11](proved-generatorArity-1.md) | 11 | 22 |
| generatorArityNames | [1–3](proved-generatorArityNames-1.md) | 3 | 6 |
| generatorAsyncFactory | [1–8](proved-generatorAsyncFactory-1.md) | 8 | 16 |
| generatorAsyncFactoryDynamic | [1–2](proved-generatorAsyncFactoryDynamic-1.md) | 2 | 4 |
| generatorAsyncFactoryIntrinsic | [1–1](proved-generatorAsyncFactoryIntrinsic-1.md) | 1 | 2 |
| generatorAsyncFactoryProperty | [1–6](proved-generatorAsyncFactoryProperty-1.md) | 6 | 12 |
| generatorAsyncFactoryRealm | [1–1](proved-generatorAsyncFactoryRealm-1.md) | 1 | 2 |
| generatorAsyncFactoryStar | [1–1](proved-generatorAsyncFactoryStar-1.md) | 1 | 2 |
| generatorAsyncMeta | [1–4](proved-generatorAsyncMeta-1.md) | 4 | 8 |
| generatorAsyncMetaDynamic | [1–2](proved-generatorAsyncMetaDynamic-1.md) | 2 | 4 |
| generatorAsyncMetaDynamicProperty | [1–3](proved-generatorAsyncMetaDynamicProperty-1.md) | 3 | 6 |
| generatorAsyncMetaProperty | [1–20](proved-generatorAsyncMetaProperty-1.md) | 20 | 40 |
| generatorAwait | [1–8](proved-generatorAwait-1.md) | 8 | 16 |
| generatorCaptured | [1–6](proved-generatorCaptured-1.md) | 6 | 6 |
| generatorClosed | [1–2](proved-generatorClosed-1.md) | 2 | 4 |
| generatorConstructRealm | [1–1](proved-generatorConstructRealm-1.md) | 1 | 2 |
| generatorConstructRealms | [1–1](proved-generatorConstructRealms-1.md) | 1 | 2 |
| generatorControl | [1–33](proved-generatorControl-1.md) | 33 | 66 |
| generatorEvalParams | [1–16](proved-generatorEvalParams-1.md) | 16 | 16 |
| generatorFallback | [1–1](proved-generatorFallback-1.md) | 1 | 2 |
| generatorFormal | [1–3](proved-generatorFormal-1.md) | 3 | 6 |
| generatorFrozen | [1–2](proved-generatorFrozen-1.md) | 2 | 2 |
| generatorFrozenStrict | [1–2](proved-generatorFrozenStrict-1.md) | 2 | 2 |
| generatorGoal | [1–5](proved-generatorGoal-1.md) | 5 | 10 |
| generatorGoalIntrinsic | [1–1](proved-generatorGoalIntrinsic-1.md) | 1 | 2 |
| generatorInit | [1–4](proved-generatorInit-1.md) | 4 | 8 |
| generatorMeta | [1–42](proved-generatorMeta-1.md) | 42 | 84 |
| generatorMetaConstructor | [1–3](proved-generatorMetaConstructor-1.md) | 3 | 6 |
| generatorMetaProperty | [1–23](proved-generatorMetaProperty-1.md) | 23 | 46 |
| generatorMethod | [1–68](proved-generatorMethod-1.md) | 68 | 127 |
| generatorParamThrow | [1–24](proved-generatorParamThrow-1.md) | 24 | 48 |
| generatorPatternThrow | [1–400](proved-generatorPatternThrow-1.md) | 400 | 800 |
| generatorPatternThrow | [401–416](proved-generatorPatternThrow-2.md) | 16 | 32 |
| generatorRealm | [1–1](proved-generatorRealm-1.md) | 1 | 2 |
| generatorResource | [1–1](proved-generatorResource-1.md) | 1 | 2 |
| generatorSyncPromise | [1–2](proved-generatorSyncPromise-1.md) | 2 | 4 |
| generatorYieldGlobal | [1–1](proved-generatorYieldGlobal-1.md) | 1 | 1 |
| globalBagFailure | [1–1](proved-globalBagFailure-1.md) | 1 | 2 |
| globalBridge | [1–5](proved-globalBridge-1.md) | 5 | 10 |
| globalConstructor | [1–17](proved-globalConstructor-1.md) | 17 | 34 |
| globalDynamicConstructor | [1–1](proved-globalDynamicConstructor-1.md) | 1 | 2 |
| globalHelper | [1–4](proved-globalHelper-1.md) | 4 | 8 |
| globalIdentity | [1–6](proved-globalIdentity-1.md) | 6 | 12 |
| globalIdentityStrict | [1–2](proved-globalIdentityStrict-1.md) | 2 | 2 |
| globalLayer | [1–3](proved-globalLayer-1.md) | 3 | 6 |
| globalLayerSloppy | [1–2](proved-globalLayerSloppy-1.md) | 2 | 2 |
| globalLockedShadow | [1–1](proved-globalLockedShadow-1.md) | 1 | 2 |
| globalPrimitive | [1–7](proved-globalPrimitive-1.md) | 7 | 14 |
| globalPrimitiveEval | [1–1](proved-globalPrimitiveEval-1.md) | 1 | 2 |
| globalPrimitiveSloppy | [1–7](proved-globalPrimitiveSloppy-1.md) | 7 | 7 |
| globalPrimitiveStrict | [1–1](proved-globalPrimitiveStrict-1.md) | 1 | 1 |
| globalSelected | [1–2](proved-globalSelected-1.md) | 2 | 4 |
| globalSelectedEval | [1–1](proved-globalSelectedEval-1.md) | 1 | 2 |
| globalTop | [1–2](proved-globalTop-1.md) | 2 | 4 |
| globalTopSloppy | [1–2](proved-globalTopSloppy-1.md) | 2 | 2 |
| globalTopStrict | [1–3](proved-globalTopStrict-1.md) | 3 | 3 |
| globalVisibility | [1–12](proved-globalVisibility-1.md) | 12 | 24 |
| globalVisibilityEval | [1–8](proved-globalVisibilityEval-1.md) | 8 | 16 |
| gradualUnderflow | [1–1](proved-gradualUnderflow-1.md) | 1 | 2 |
| groupedRef | [1–1](proved-groupedRef-1.md) | 1 | 2 |
| groupedRefSloppy | [1–2](proved-groupedRefSloppy-1.md) | 2 | 2 |
| harnessArray | [1–12](proved-harnessArray-1.md) | 12 | 24 |
| harnessAsyncSelf | [1–2](proved-harnessAsyncSelf-1.md) | 2 | 4 |
| harnessAsyncSelfArray | [1–2](proved-harnessAsyncSelfArray-1.md) | 2 | 4 |
| harnessCatchDetach | [1–1](proved-harnessCatchDetach-1.md) | 1 | 2 |
| harnessCatchMissing | [1–1](proved-harnessCatchMissing-1.md) | 1 | 2 |
| harnessCatchOrder | [1–1](proved-harnessCatchOrder-1.md) | 1 | 2 |
| harnessCatchTyped | [1–1](proved-harnessCatchTyped-1.md) | 1 | 2 |
| harnessColumns | [1–1](proved-harnessColumns-1.md) | 1 | 2 |
| harnessConstruct | [1–1](proved-harnessConstruct-1.md) | 1 | 2 |
| harnessDates | [1–1](proved-harnessDates-1.md) | 1 | 2 |
| harnessDeep | [1–7](proved-harnessDeep-1.md) | 7 | 14 |
| harnessFactsHex | [1–1](proved-harnessFactsHex-1.md) | 1 | 2 |
| harnessFactsLimit | [1–1](proved-harnessFactsLimit-1.md) | 1 | 2 |
| harnessFactsLocale | [1–1](proved-harnessFactsLocale-1.md) | 1 | 2 |
| harnessFactsNaN | [1–1](proved-harnessFactsNaN-1.md) | 1 | 2 |
| harnessGlobalIntrinsic | [1–1](proved-harnessGlobalIntrinsic-1.md) | 1 | 2 |
| harnessGlobalThis | [1–1](proved-harnessGlobalThis-1.md) | 1 | 2 |
| harnessMatrix | [1–3](proved-harnessMatrix-1.md) | 3 | 6 |
| harnessNative | [1–1](proved-harnessNative-1.md) | 1 | 2 |
| harnessProbe | [1–12](proved-harnessProbe-1.md) | 12 | 24 |
| harnessProxy | [1–2](proved-harnessProxy-1.md) | 2 | 4 |
| harnessRelative | [1–1](proved-harnessRelative-1.md) | 1 | 2 |
| harnessRestore | [1–5](proved-harnessRestore-1.md) | 5 | 10 |
| harnessRoster | [1–1](proved-harnessRoster-1.md) | 1 | 2 |
| harnessSelf | [1–22](proved-harnessSelf-1.md) | 22 | 44 |
| harnessTyped | [1–1](proved-harnessTyped-1.md) | 1 | 2 |
| harnessVerify | [1–6](proved-harnessVerify-1.md) | 6 | 12 |
| hashbangEval | [1–3](proved-hashbangEval-1.md) | 3 | 6 |
| hashbangFunction | [1–1](proved-hashbangFunction-1.md) | 1 | 2 |
| hashbangScript | [1–5](proved-hashbangScript-1.md) | 5 | 5 |
| heritage | [1–98](proved-heritage-1.md) | 98 | 196 |
| htmlDDAAsync | [1–1](proved-htmlDDAAsync-1.md) | 1 | 2 |
| htmlDDADefaults | [1–5](proved-htmlDDADefaults-1.md) | 5 | 10 |
| htmlDDADelegate | [1–4](proved-htmlDDADelegate-1.md) | 4 | 8 |
| htmlDDAFrom | [1–1](proved-htmlDDAFrom-1.md) | 1 | 2 |
| htmlDDAHeritage | [1–2](proved-htmlDDAHeritage-1.md) | 2 | 4 |
| htmlDDANullish | [1–1](proved-htmlDDANullish-1.md) | 1 | 2 |
| htmlDDAOperators | [1–16](proved-htmlDDAOperators-1.md) | 16 | 32 |
| htmlDDAProtocol | [1–6](proved-htmlDDAProtocol-1.md) | 6 | 12 |
| htmlDDAReflect | [1–1](proved-htmlDDAReflect-1.md) | 1 | 2 |
| htmlDDATypedFrom | [1–1](proved-htmlDDATypedFrom-1.md) | 1 | 2 |
| identifierProps | [1–12](proved-identifierProps-1.md) | 12 | 24 |
| identifierRead | [1–2](proved-identifierRead-1.md) | 2 | 4 |
| identifierWalk | [1–5](proved-identifierWalk-1.md) | 5 | 10 |
| identifierWalkSloppy | [1–5](proved-identifierWalkSloppy-1.md) | 5 | 5 |
| ifChoice | [1–16](proved-ifChoice-1.md) | 16 | 32 |
| ifChoiceEval | [1–1](proved-ifChoiceEval-1.md) | 1 | 2 |
| immediateCalls | [1–1](proved-immediateCalls-1.md) | 1 | 2 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| inheritedCallback | [1–72](proved-inheritedCallback-1.md) | 72 | 144 |
| integrityPatch | [1–2](proved-integrityPatch-1.md) | 2 | 4 |
| intlArrayInvoke | [1–1](proved-intlArrayInvoke-1.md) | 1 | 2 |
| intlArrayNumber | [1–1](proved-intlArrayNumber-1.md) | 1 | 2 |
| intlArrayNumberTyped | [1–1](proved-intlArrayNumberTyped-1.md) | 1 | 2 |
| intlAvailable | [1–8](proved-intlAvailable-1.md) | 8 | 16 |
| intlAvailableHelper | [1–2](proved-intlAvailableHelper-1.md) | 2 | 4 |
| intlBigDecimal | [1–2](proved-intlBigDecimal-1.md) | 2 | 4 |
| intlBound | [1–6](proved-intlBound-1.md) | 6 | 12 |
| intlBoundFields | [1–7](proved-intlBoundFields-1.md) | 7 | 14 |
| intlBoundFieldsArray | [1–3](proved-intlBoundFieldsArray-1.md) | 3 | 6 |
| intlBoundFieldsProperty | [1–6](proved-intlBoundFieldsProperty-1.md) | 6 | 12 |
| intlBrand | [1–31](proved-intlBrand-1.md) | 31 | 62 |
| intlBuiltin | [1–4](proved-intlBuiltin-1.md) | 4 | 8 |
| intlBuiltinHelper | [1–21](proved-intlBuiltinHelper-1.md) | 21 | 42 |
| intlCalendarChoice | [1–2](proved-intlCalendarChoice-1.md) | 2 | 4 |
| intlCalendarFuture | [1–1](proved-intlCalendarFuture-1.md) | 1 | 2 |
| intlCalendarOverride | [1–1](proved-intlCalendarOverride-1.md) | 1 | 2 |
| intlCanonical | [1–1](proved-intlCanonical-1.md) | 1 | 2 |
| intlCanonicalArray | [1–3](proved-intlCanonicalArray-1.md) | 3 | 6 |
| intlCanonicalEffects | [1–3](proved-intlCanonicalEffects-1.md) | 3 | 6 |
| intlCanonicalEffectsArray | [1–2](proved-intlCanonicalEffectsArray-1.md) | 2 | 4 |
| intlCanonicalReturn | [1–1](proved-intlCanonicalReturn-1.md) | 1 | 2 |
| intlCanonicalReturnArray | [1–1](proved-intlCanonicalReturnArray-1.md) | 1 | 2 |
| intlCanonicalReturnProperty | [1–1](proved-intlCanonicalReturnProperty-1.md) | 1 | 2 |
| intlCase | [1–6](proved-intlCase-1.md) | 6 | 12 |
| intlCaseDotted | [1–1](proved-intlCaseDotted-1.md) | 1 | 2 |
| intlCatalogDisplayHelper | [1–1](proved-intlCatalogDisplayHelper-1.md) | 1 | 2 |
| intlCatalogEntry | [1–3](proved-intlCatalogEntry-1.md) | 3 | 6 |
| intlCatalogEntryHelper | [1–6](proved-intlCatalogEntryHelper-1.md) | 6 | 12 |
| intlCatalogKeys | [1–1](proved-intlCatalogKeys-1.md) | 1 | 2 |
| intlCatalogKeysCompare | [1–1](proved-intlCatalogKeysCompare-1.md) | 1 | 2 |
| intlCatalogShape | [1–4](proved-intlCatalogShape-1.md) | 4 | 8 |
| intlCatalogShapeHelper | [1–2](proved-intlCatalogShapeHelper-1.md) | 2 | 4 |
| intlChoice | [1–6](proved-intlChoice-1.md) | 6 | 12 |
| intlClockDigits | [1–1](proved-intlClockDigits-1.md) | 1 | 2 |
| intlCollatorData | [1–1](proved-intlCollatorData-1.md) | 1 | 2 |
| intlCollatorDataPhone | [1–1](proved-intlCollatorDataPhone-1.md) | 1 | 2 |
| intlCollatorDataUsage | [1–1](proved-intlCollatorDataUsage-1.md) | 1 | 2 |
| intlCollatorEqual | [1–1](proved-intlCollatorEqual-1.md) | 1 | 2 |
| intlCollatorFilter | [1–1](proved-intlCollatorFilter-1.md) | 1 | 2 |
| intlCollatorIgnored | [1–1](proved-intlCollatorIgnored-1.md) | 1 | 2 |
| intlCollatorKeys | [1–2](proved-intlCollatorKeys-1.md) | 2 | 4 |
| intlCollatorKeysCo | [1–1](proved-intlCollatorKeysCo-1.md) | 1 | 2 |
| intlCollatorKeysTag | [1–2](proved-intlCollatorKeysTag-1.md) | 2 | 4 |
| intlCollatorKeysUsage | [1–1](proved-intlCollatorKeysUsage-1.md) | 1 | 2 |
| intlCollatorPunct | [1–1](proved-intlCollatorPunct-1.md) | 1 | 2 |
| intlCollatorPunctDefaults | [1–1](proved-intlCollatorPunctDefaults-1.md) | 1 | 2 |
| intlCollatorPunctScale | [1–1](proved-intlCollatorPunctScale-1.md) | 1 | 2 |
| intlCollatorRequested | [1–1](proved-intlCollatorRequested-1.md) | 1 | 2 |
| intlCollatorRequestedOptions | [1–1](proved-intlCollatorRequestedOptions-1.md) | 1 | 2 |
| intlCollatorResolved | [1–1](proved-intlCollatorResolved-1.md) | 1 | 2 |
| intlCollatorSort | [1–1](proved-intlCollatorSort-1.md) | 1 | 2 |
| intlCollatorSortLocale | [1–1](proved-intlCollatorSortLocale-1.md) | 1 | 2 |
| intlCompact | [1–10](proved-intlCompact-1.md) | 10 | 20 |
| intlCompare | [1–3](proved-intlCompare-1.md) | 3 | 6 |
| intlConstruction | [1–21](proved-intlConstruction-1.md) | 21 | 42 |
| intlConstructionHelper | [1–1](proved-intlConstructionHelper-1.md) | 1 | 2 |
| intlConstructorLocales | [1–4](proved-intlConstructorLocales-1.md) | 4 | 8 |
| intlConversion | [1–7](proved-intlConversion-1.md) | 7 | 14 |
| intlCurrencyBase | [1–2](proved-intlCurrencyBase-1.md) | 2 | 4 |
| intlDateCalendar | [1–3](proved-intlDateCalendar-1.md) | 3 | 6 |
| intlDateCapture | [1–2](proved-intlDateCapture-1.md) | 2 | 4 |
| intlDateCollapse | [1–2](proved-intlDateCollapse-1.md) | 2 | 4 |
| intlDateConflict | [1–2](proved-intlDateConflict-1.md) | 2 | 4 |
| intlDateEdge | [1–4](proved-intlDateEdge-1.md) | 4 | 8 |
| intlDateErrors | [1–4](proved-intlDateErrors-1.md) | 4 | 8 |
| intlDateFraction | [1–4](proved-intlDateFraction-1.md) | 4 | 8 |
| intlDateGetters | [1–1](proved-intlDateGetters-1.md) | 1 | 2 |
| intlDateKind | [1–4](proved-intlDateKind-1.md) | 4 | 8 |
| intlDateMirror | [1–1](proved-intlDateMirror-1.md) | 1 | 2 |
| intlDateOffset | [1–1](proved-intlDateOffset-1.md) | 1 | 2 |
| intlDatePlainParts | [1–10](proved-intlDatePlainParts-1.md) | 10 | 20 |
| intlDatePlainText | [1–10](proved-intlDatePlainText-1.md) | 10 | 20 |
| intlDateReceiver | [1–2](proved-intlDateReceiver-1.md) | 2 | 4 |
| intlDateString | [1–4](proved-intlDateString-1.md) | 4 | 8 |
| intlDateStyle | [1–2](proved-intlDateStyle-1.md) | 2 | 4 |
| intlDateStylePattern | [1–3](proved-intlDateStylePattern-1.md) | 3 | 6 |
| intlDateSystems | [1–1](proved-intlDateSystems-1.md) | 1 | 2 |
| intlDateSystemsCasing | [1–1](proved-intlDateSystemsCasing-1.md) | 1 | 2 |
| intlDateTaint | [1–1](proved-intlDateTaint-1.md) | 1 | 2 |
| intlDateUpdate | [1–2](proved-intlDateUpdate-1.md) | 2 | 4 |
| intlDateZone | [1–2](proved-intlDateZone-1.md) | 2 | 4 |
| intlDateZoned | [1–4](proved-intlDateZoned-1.md) | 4 | 8 |
| intlDayPeriod | [1–6](proved-intlDayPeriod-1.md) | 6 | 12 |
| intlDecimalRound | [1–30](proved-intlDecimalRound-1.md) | 30 | 60 |
| intlDigitCoercion | [1–2](proved-intlDigitCoercion-1.md) | 2 | 4 |
| intlDigitOptions | [1–6](proved-intlDigitOptions-1.md) | 6 | 12 |
| intlDigitReads | [1–3](proved-intlDigitReads-1.md) | 3 | 6 |
| intlDisplay | [1–6](proved-intlDisplay-1.md) | 6 | 12 |
| intlDisplayCode | [1–6](proved-intlDisplayCode-1.md) | 6 | 12 |
| intlDisplayErrors | [1–5](proved-intlDisplayErrors-1.md) | 5 | 10 |
| intlDisplayExtra | [1–1](proved-intlDisplayExtra-1.md) | 1 | 2 |
| intlDisplayVariants | [1–1](proved-intlDisplayVariants-1.md) | 1 | 2 |
| intlDurationClock | [1–3](proved-intlDurationClock-1.md) | 3 | 6 |
| intlDurationComponents | [1–4](proved-intlDurationComponents-1.md) | 4 | 8 |
| intlDurationDigital | [1–4](proved-intlDurationDigital-1.md) | 4 | 8 |
| intlDurationOpts | [1–1](proved-intlDurationOpts-1.md) | 1 | 2 |
| intlDurationPattern | [1–15](proved-intlDurationPattern-1.md) | 15 | 30 |
| intlDurationPatternParts | [1–15](proved-intlDurationPatternParts-1.md) | 15 | 30 |
| intlDurationReject | [1–4](proved-intlDurationReject-1.md) | 4 | 8 |
| intlDurationStyles | [1–3](proved-intlDurationStyles-1.md) | 3 | 6 |
| intlDurationStylesKeys | [1–1](proved-intlDurationStylesKeys-1.md) | 1 | 2 |
| intlDurationTemporal | [1–3](proved-intlDurationTemporal-1.md) | 3 | 6 |
| intlDurationTemporalParts | [1–3](proved-intlDurationTemporalParts-1.md) | 3 | 6 |
| intlDurationTime | [1–1](proved-intlDurationTime-1.md) | 1 | 2 |
| intlDurationZero | [1–1](proved-intlDurationZero-1.md) | 1 | 2 |
| intlEmptyOptions | [1–6](proved-intlEmptyOptions-1.md) | 6 | 12 |
| intlEmptyOptionsPlural | [1–1](proved-intlEmptyOptionsPlural-1.md) | 1 | 2 |
| intlEmptyOptionsYear | [1–1](proved-intlEmptyOptionsYear-1.md) | 1 | 2 |
| intlExponent | [1–10](proved-intlExponent-1.md) | 10 | 20 |
| intlFallback | [1–5](proved-intlFallback-1.md) | 5 | 10 |
| intlFallbackProperty | [1–2](proved-intlFallbackProperty-1.md) | 2 | 4 |
| intlFirstDay | [1–2](proved-intlFirstDay-1.md) | 2 | 4 |
| intlFormatBig | [1–1](proved-intlFormatBig-1.md) | 1 | 2 |
| intlFormatBound | [1–1](proved-intlFormatBound-1.md) | 1 | 2 |
| intlFormatMap | [1–1](proved-intlFormatMap-1.md) | 1 | 2 |
| intlGetter | [1–31](proved-intlGetter-1.md) | 31 | 62 |
| intlGrouping | [1–6](proved-intlGrouping-1.md) | 6 | 12 |
| intlGroupingOptions | [1–2](proved-intlGroupingOptions-1.md) | 2 | 4 |
| intlHourCycle | [1–1](proved-intlHourCycle-1.md) | 1 | 2 |
| intlHourDate | [1–1](proved-intlHourDate-1.md) | 1 | 2 |
| intlHourHelper | [1–1](proved-intlHourHelper-1.md) | 1 | 2 |
| intlHourLocale | [1–1](proved-intlHourLocale-1.md) | 1 | 2 |
| intlHourTime | [1–1](proved-intlHourTime-1.md) | 1 | 2 |
| intlIgnored | [1–3](proved-intlIgnored-1.md) | 3 | 6 |
| intlInertKeys | [1–1](proved-intlInertKeys-1.md) | 1 | 2 |
| intlInertKeysDate | [1–1](proved-intlInertKeysDate-1.md) | 1 | 2 |
| intlInstance | [1–5](proved-intlInstance-1.md) | 5 | 10 |
| intlIntrinsic | [1–4](proved-intlIntrinsic-1.md) | 4 | 8 |
| intlIntrinsicPrototype | [1–4](proved-intlIntrinsicPrototype-1.md) | 4 | 8 |
| intlInvalidOptions | [1–12](proved-intlInvalidOptions-1.md) | 12 | 24 |
| intlIterable | [1–13](proved-intlIterable-1.md) | 13 | 26 |
| intlIterableArray | [1–1](proved-intlIterableArray-1.md) | 1 | 2 |
| intlKeyword | [1–8](proved-intlKeyword-1.md) | 8 | 16 |
| intlLanguageId | [1–6](proved-intlLanguageId-1.md) | 6 | 12 |
| intlLanguageTags | [1–7](proved-intlLanguageTags-1.md) | 7 | 14 |
| intlLanguageTagsTable | [1–4](proved-intlLanguageTagsTable-1.md) | 4 | 8 |
| intlLegacy | [1–6](proved-intlLegacy-1.md) | 6 | 12 |
| intlLegacyMatch | [1–3](proved-intlLegacyMatch-1.md) | 3 | 6 |
| intlListRender | [1–16](proved-intlListRender-1.md) | 16 | 32 |
| intlLocaleConvert | [1–1](proved-intlLocaleConvert-1.md) | 1 | 2 |
| intlLocaleDirection | [1–2](proved-intlLocaleDirection-1.md) | 2 | 4 |
| intlLocaleErrors | [1–8](proved-intlLocaleErrors-1.md) | 8 | 16 |
| intlLocaleInfo | [1–9](proved-intlLocaleInfo-1.md) | 9 | 18 |
| intlLocaleInfoCompare | [1–1](proved-intlLocaleInfoCompare-1.md) | 1 | 2 |
| intlLocaleInfoData | [1–2](proved-intlLocaleInfoData-1.md) | 2 | 4 |
| intlLocaleLegacy | [1–1](proved-intlLocaleLegacy-1.md) | 1 | 2 |
| intlLocaleLength | [1–2](proved-intlLocaleLength-1.md) | 2 | 4 |
| intlLocaleLengthArray | [1–1](proved-intlLocaleLengthArray-1.md) | 1 | 2 |
| intlLocaleLikely | [1–3](proved-intlLocaleLikely-1.md) | 3 | 6 |
| intlLocaleLookup | [1–5](proved-intlLocaleLookup-1.md) | 5 | 10 |
| intlLocaleLookupOrder | [1–1](proved-intlLocaleLookupOrder-1.md) | 1 | 2 |
| intlLocaleOriginal | [1–5](proved-intlLocaleOriginal-1.md) | 5 | 10 |
| intlLocaleRange | [1–9](proved-intlLocaleRange-1.md) | 9 | 18 |
| intlLocaleRangeWeek | [1–1](proved-intlLocaleRangeWeek-1.md) | 1 | 2 |
| intlLocaleShapes | [1–5](proved-intlLocaleShapes-1.md) | 5 | 10 |
| intlLocaleSlot | [1–4](proved-intlLocaleSlot-1.md) | 4 | 8 |
| intlLocaleSlotArray | [1–1](proved-intlLocaleSlotArray-1.md) | 1 | 2 |
| intlLocaleTraps | [1–2](proved-intlLocaleTraps-1.md) | 2 | 4 |
| intlLunarCompare | [1–1](proved-intlLunarCompare-1.md) | 1 | 2 |
| intlLunarCycle | [1–1](proved-intlLunarCycle-1.md) | 1 | 2 |
| intlLunarCycleCount | [1–1](proved-intlLunarCycleCount-1.md) | 1 | 2 |
| intlLunarCycleParts | [1–1](proved-intlLunarCycleParts-1.md) | 1 | 2 |
| intlLunarFields | [1–3](proved-intlLunarFields-1.md) | 3 | 6 |
| intlLunarFieldsTemporal | [1–1](proved-intlLunarFieldsTemporal-1.md) | 1 | 2 |
| intlLunarMonth | [1–1](proved-intlLunarMonth-1.md) | 1 | 2 |
| intlMathRange | [1–3](proved-intlMathRange-1.md) | 3 | 6 |
| intlMathSingle | [1–3](proved-intlMathSingle-1.md) | 3 | 6 |
| intlMathSingleNaN | [1–1](proved-intlMathSingleNaN-1.md) | 1 | 2 |
| intlModeAbrupt | [1–1](proved-intlModeAbrupt-1.md) | 1 | 2 |
| intlNamedZone | [1–2](proved-intlNamedZone-1.md) | 2 | 4 |
| intlNumberRebuild | [1–1](proved-intlNumberRebuild-1.md) | 1 | 2 |
| intlNumberResolved | [1–1](proved-intlNumberResolved-1.md) | 1 | 2 |
| intlNumberSpan | [1–2](proved-intlNumberSpan-1.md) | 2 | 4 |
| intlNumberSpanParts | [1–1](proved-intlNumberSpanParts-1.md) | 1 | 2 |
| intlNumberUnit | [1–4](proved-intlNumberUnit-1.md) | 4 | 8 |
| intlNumeral | [1–6](proved-intlNumeral-1.md) | 6 | 12 |
| intlNumericAbrupt | [1–3](proved-intlNumericAbrupt-1.md) | 3 | 6 |
| intlOptionBox | [1–4](proved-intlOptionBox-1.md) | 4 | 8 |
| intlOptions | [1–12](proved-intlOptions-1.md) | 12 | 24 |
| intlOptionsPlural | [1–1](proved-intlOptionsPlural-1.md) | 1 | 2 |
| intlOptionsProjected | [1–9](proved-intlOptionsProjected-1.md) | 9 | 18 |
| intlOptionsProjectedProperty | [1–1](proved-intlOptionsProjectedProperty-1.md) | 1 | 2 |
| intlOrder | [1–4](proved-intlOrder-1.md) | 4 | 8 |
| intlOrderObserver | [1–3](proved-intlOrderObserver-1.md) | 3 | 6 |
| intlOrderObserverPlural | [1–1](proved-intlOrderObserverPlural-1.md) | 1 | 2 |
| intlParent | [1–4](proved-intlParent-1.md) | 4 | 8 |
| intlPlainNumber | [1–3](proved-intlPlainNumber-1.md) | 3 | 6 |
| intlPlainSpecial | [1–2](proved-intlPlainSpecial-1.md) | 2 | 4 |
| intlPluralData | [1–1](proved-intlPluralData-1.md) | 1 | 2 |
| intlPluralDataRange | [1–1](proved-intlPluralDataRange-1.md) | 1 | 2 |
| intlPluralFrench | [1–1](proved-intlPluralFrench-1.md) | 1 | 2 |
| intlPluralMembers | [1–4](proved-intlPluralMembers-1.md) | 4 | 8 |
| intlPluralNotation | [1–2](proved-intlPluralNotation-1.md) | 2 | 4 |
| intlPluralOrder | [1–2](proved-intlPluralOrder-1.md) | 2 | 4 |
| intlPluralProperties | [1–1](proved-intlPluralProperties-1.md) | 1 | 2 |
| intlPluralSpecial | [1–1](proved-intlPluralSpecial-1.md) | 1 | 2 |
| intlPluralTaint | [1–1](proved-intlPluralTaint-1.md) | 1 | 2 |
| intlPluralText | [1–2](proved-intlPluralText-1.md) | 2 | 4 |
| intlPoisonTarget | [1–2](proved-intlPoisonTarget-1.md) | 2 | 4 |
| intlPrecisionParts | [1–1](proved-intlPrecisionParts-1.md) | 1 | 2 |
| intlPrecisionPartsDeep | [1–1](proved-intlPrecisionPartsDeep-1.md) | 1 | 2 |
| intlPreference | [1–1](proved-intlPreference-1.md) | 1 | 2 |
| intlPreferenceFeature | [1–3](proved-intlPreferenceFeature-1.md) | 3 | 6 |
| intlProbeRecord | [1–2](proved-intlProbeRecord-1.md) | 2 | 4 |
| intlProbeRecordData | [1–2](proved-intlProbeRecordData-1.md) | 2 | 4 |
| intlProperty | [1–150](proved-intlProperty-1.md) | 150 | 300 |
| intlPrototypeData | [1–1](proved-intlPrototypeData-1.md) | 1 | 2 |
| intlPrototypeTaint | [1–9](proved-intlPrototypeTaint-1.md) | 9 | 18 |
| intlRangeErrors | [1–17](proved-intlRangeErrors-1.md) | 17 | 34 |
| intlReceiverCalls | [1–14](proved-intlReceiverCalls-1.md) | 14 | 28 |
| intlRegion | [1–11](proved-intlRegion-1.md) | 11 | 22 |
| intlReject | [1–24](proved-intlReject-1.md) | 24 | 48 |
| intlRelative | [1–6](proved-intlRelative-1.md) | 6 | 12 |
| intlRelativeMatch | [1–4](proved-intlRelativeMatch-1.md) | 4 | 8 |
| intlRelativeResult | [1–1](proved-intlRelativeResult-1.md) | 1 | 2 |
| intlResolved | [1–5](proved-intlResolved-1.md) | 5 | 10 |
| intlResultOrder | [1–4](proved-intlResultOrder-1.md) | 4 | 8 |
| intlResultOrderExtensions | [1–1](proved-intlResultOrderExtensions-1.md) | 1 | 2 |
| intlResultOrderMatched | [1–4](proved-intlResultOrderMatched-1.md) | 4 | 8 |
| intlResultOrderNotation | [1–1](proved-intlResultOrderNotation-1.md) | 1 | 2 |
| intlRoundInput | [1–3](proved-intlRoundInput-1.md) | 3 | 6 |
| intlRoundMatrix | [1–1](proved-intlRoundMatrix-1.md) | 1 | 2 |
| intlSanctioned | [1–1](proved-intlSanctioned-1.md) | 1 | 2 |
| intlSanctionedFormat | [1–1](proved-intlSanctionedFormat-1.md) | 1 | 2 |
| intlSegmentEdge | [1–2](proved-intlSegmentEdge-1.md) | 2 | 4 |
| intlSegmentFields | [1–5](proved-intlSegmentFields-1.md) | 5 | 10 |
| intlSegmentIndex | [1–2](proved-intlSegmentIndex-1.md) | 2 | 4 |
| intlSegmentOffset | [1–1](proved-intlSegmentOffset-1.md) | 1 | 2 |
| intlSegmentOffsetOne | [1–1](proved-intlSegmentOffsetOne-1.md) | 1 | 2 |
| intlSegmentOptions | [1–1](proved-intlSegmentOptions-1.md) | 1 | 2 |
| intlSegmentString | [1–1](proved-intlSegmentString-1.md) | 1 | 2 |
| intlSegmentWalk | [1–3](proved-intlSegmentWalk-1.md) | 3 | 6 |
| intlSegments | [1–3](proved-intlSegments-1.md) | 3 | 6 |
| intlSegmentsProperty | [1–2](proved-intlSegmentsProperty-1.md) | 2 | 4 |
| intlSign | [1–21](proved-intlSign-1.md) | 21 | 42 |
| intlSignParts | [1–20](proved-intlSignParts-1.md) | 20 | 40 |
| intlSnapshot | [1–3](proved-intlSnapshot-1.md) | 3 | 6 |
| intlSnapshotProperty | [1–3](proved-intlSnapshotProperty-1.md) | 3 | 6 |
| intlSpeed | [1–3](proved-intlSpeed-1.md) | 3 | 6 |
| intlSpeedMeter | [1–1](proved-intlSpeedMeter-1.md) | 1 | 2 |
| intlSpeedParts | [1–3](proved-intlSpeedParts-1.md) | 3 | 6 |
| intlSpeedSpacing | [1–2](proved-intlSpeedSpacing-1.md) | 2 | 4 |
| intlSpeedSpacingParts | [1–2](proved-intlSpeedSpacingParts-1.md) | 2 | 4 |
| intlStyleDigits | [1–2](proved-intlStyleDigits-1.md) | 2 | 4 |
| intlSubclass | [1–3](proved-intlSubclass-1.md) | 3 | 6 |
| intlSubclassCompare | [1–1](proved-intlSubclassCompare-1.md) | 1 | 2 |
| intlSubclassMethod | [1–4](proved-intlSubclassMethod-1.md) | 4 | 8 |
| intlSubsecond | [1–2](proved-intlSubsecond-1.md) | 2 | 4 |
| intlSubsecondRange | [1–2](proved-intlSubsecondRange-1.md) | 2 | 4 |
| intlSupportedDefault | [1–4](proved-intlSupportedDefault-1.md) | 4 | 8 |
| intlSupportedEmpty | [1–10](proved-intlSupportedEmpty-1.md) | 10 | 20 |
| intlSupportedEmptyArray | [1–2](proved-intlSupportedEmptyArray-1.md) | 2 | 4 |
| intlSupportedLists | [1–4](proved-intlSupportedLists-1.md) | 4 | 8 |
| intlSupportedOptions | [1–1](proved-intlSupportedOptions-1.md) | 1 | 2 |
| intlSupportedShape | [1–3](proved-intlSupportedShape-1.md) | 3 | 6 |
| intlSupportedSpecific | [1–2](proved-intlSupportedSpecific-1.md) | 2 | 4 |
| intlSurface | [1–34](proved-intlSurface-1.md) | 34 | 68 |
| intlSystemChoice | [1–1](proved-intlSystemChoice-1.md) | 1 | 2 |
| intlSystemChoiceIncludes | [1–1](proved-intlSystemChoiceIncludes-1.md) | 1 | 2 |
| intlSystemDigits | [1–1](proved-intlSystemDigits-1.md) | 1 | 2 |
| intlTag | [1–17](proved-intlTag-1.md) | 17 | 34 |
| intlTagAlias | [1–4](proved-intlTagAlias-1.md) | 4 | 8 |
| intlTagAliasRegion | [1–2](proved-intlTagAliasRegion-1.md) | 2 | 4 |
| intlTagAliasZone | [1–1](proved-intlTagAliasZone-1.md) | 1 | 2 |
| intlTagBase | [1–5](proved-intlTagBase-1.md) | 5 | 10 |
| intlTagOrder | [1–5](proved-intlTagOrder-1.md) | 5 | 10 |
| intlTaintedIndex | [1–4](proved-intlTaintedIndex-1.md) | 4 | 8 |
| intlTarget | [1–2](proved-intlTarget-1.md) | 2 | 4 |
| intlTargetRealm | [1–10](proved-intlTargetRealm-1.md) | 10 | 20 |
| intlTemporalEra | [1–2](proved-intlTemporalEra-1.md) | 2 | 4 |
| intlTemporalLongDay | [1–1](proved-intlTemporalLongDay-1.md) | 1 | 2 |
| intlTemporalOverlap | [1–4](proved-intlTemporalOverlap-1.md) | 4 | 8 |
| intlTemporalStyle | [1–5](proved-intlTemporalStyle-1.md) | 5 | 10 |
| intlTemporalZone | [1–2](proved-intlTemporalZone-1.md) | 2 | 4 |
| intlTemporalZoneParts | [1–2](proved-intlTemporalZoneParts-1.md) | 2 | 4 |
| intlTestOptions | [1–4](proved-intlTestOptions-1.md) | 4 | 8 |
| intlTestString | [1–10](proved-intlTestString-1.md) | 10 | 20 |
| intlTransform | [1–1](proved-intlTransform-1.md) | 1 | 2 |
| intlTransformRFC | [1–2](proved-intlTransformRFC-1.md) | 2 | 4 |
| intlUnboundMethods | [1–8](proved-intlUnboundMethods-1.md) | 8 | 16 |
| intlUnbox | [1–3](proved-intlUnbox-1.md) | 3 | 6 |
| intlUnicodeKeys | [1–1](proved-intlUnicodeKeys-1.md) | 1 | 2 |
| intlZoneClock | [1–2](proved-intlZoneClock-1.md) | 2 | 4 |
| intrinsicIntegrity | [1–74](proved-intrinsicIntegrity-1.md) | 74 | 148 |
| intrinsicOwn | [1–203](proved-intrinsicOwn-1.md) | 203 | 406 |
| intrinsicPresence | [1–42](proved-intrinsicPresence-1.md) | 42 | 84 |
| intrinsicType | [1–64](proved-intrinsicType-1.md) | 64 | 128 |
| intrinsicVerify | [1–130](proved-intrinsicVerify-1.md) | 130 | 260 |
| isArrayScript | [1–26](proved-isArrayScript-1.md) | 26 | 52 |
| iterations | [1–238](proved-iterations-1.md) | 238 | 388 |
| iteratorAccess | [1–19](proved-iteratorAccess-1.md) | 19 | 38 |
| iteratorAccessArray | [1–3](proved-iteratorAccessArray-1.md) | 3 | 6 |
| iteratorActuals | [1–8](proved-iteratorActuals-1.md) | 8 | 8 |
| iteratorAdapt | [1–5](proved-iteratorAdapt-1.md) | 5 | 10 |
| iteratorArguments | [1–10](proved-iteratorArguments-1.md) | 10 | 20 |
| iteratorArrayCtor | [1–1](proved-iteratorArrayCtor-1.md) | 1 | 2 |
| iteratorArrayMeta | [1–4](proved-iteratorArrayMeta-1.md) | 4 | 8 |
| iteratorArrayResult | [1–2](proved-iteratorArrayResult-1.md) | 2 | 4 |
| iteratorAsyncCtor | [1–1](proved-iteratorAsyncCtor-1.md) | 1 | 2 |
| iteratorAsyncMeta | [1–3](proved-iteratorAsyncMeta-1.md) | 3 | 6 |
| iteratorAt | [1–2](proved-iteratorAt-1.md) | 2 | 4 |
| iteratorAttempt | [1–11](proved-iteratorAttempt-1.md) | 11 | 22 |
| iteratorBinding | [1–3](proved-iteratorBinding-1.md) | 3 | 6 |
| iteratorBoolean | [1–9](proved-iteratorBoolean-1.md) | 9 | 18 |
| iteratorBooleanArray | [1–6](proved-iteratorBooleanArray-1.md) | 6 | 12 |
| iteratorBox | [1–3](proved-iteratorBox-1.md) | 3 | 6 |
| iteratorBrand | [1–3](proved-iteratorBrand-1.md) | 3 | 6 |
| iteratorBuffer | [1–9](proved-iteratorBuffer-1.md) | 9 | 18 |
| iteratorBuild | [1–4](proved-iteratorBuild-1.md) | 4 | 8 |
| iteratorBuildProperties | [1–2](proved-iteratorBuildProperties-1.md) | 2 | 4 |
| iteratorCells | [1–7](proved-iteratorCells-1.md) | 7 | 14 |
| iteratorCellsArray | [1–1](proved-iteratorCellsArray-1.md) | 1 | 2 |
| iteratorClosure | [1–11](proved-iteratorClosure-1.md) | 11 | 22 |
| iteratorConcat | [1–18](proved-iteratorConcat-1.md) | 18 | 36 |
| iteratorConcatArray | [1–2](proved-iteratorConcatArray-1.md) | 2 | 4 |
| iteratorConcatMeta | [1–3](proved-iteratorConcatMeta-1.md) | 3 | 6 |
| iteratorConcatOpen | [1–6](proved-iteratorConcatOpen-1.md) | 6 | 12 |
| iteratorConcatSequence | [1–3](proved-iteratorConcatSequence-1.md) | 3 | 6 |
| iteratorConcatShape | [1–5](proved-iteratorConcatShape-1.md) | 5 | 10 |
| iteratorConcatSteps | [1–2](proved-iteratorConcatSteps-1.md) | 2 | 4 |
| iteratorConsumer | [1–2](proved-iteratorConsumer-1.md) | 2 | 4 |
| iteratorCopy | [1–12](proved-iteratorCopy-1.md) | 12 | 24 |
| iteratorCounter | [1–2](proved-iteratorCounter-1.md) | 2 | 4 |
| iteratorCounterArray | [1–1](proved-iteratorCounterArray-1.md) | 1 | 2 |
| iteratorCrossBrand | [1–2](proved-iteratorCrossBrand-1.md) | 2 | 4 |
| iteratorDetach | [1–1](proved-iteratorDetach-1.md) | 1 | 2 |
| iteratorDispose | [1–3](proved-iteratorDispose-1.md) | 3 | 6 |
| iteratorDisposeMetadata | [1–3](proved-iteratorDisposeMetadata-1.md) | 3 | 6 |
| iteratorEager | [1–11](proved-iteratorEager-1.md) | 11 | 22 |
| iteratorFillResize | [1–1](proved-iteratorFillResize-1.md) | 1 | 2 |
| iteratorFind | [1–26](proved-iteratorFind-1.md) | 26 | 52 |
| iteratorFindSloppy | [1–4](proved-iteratorFindSloppy-1.md) | 4 | 4 |
| iteratorFindStrict | [1–4](proved-iteratorFindStrict-1.md) | 4 | 4 |
| iteratorFlatDelegate | [1–1](proved-iteratorFlatDelegate-1.md) | 1 | 2 |
| iteratorFloat | [1–2](proved-iteratorFloat-1.md) | 2 | 4 |
| iteratorForeignWrapper | [1–1](proved-iteratorForeignWrapper-1.md) | 1 | 2 |
| iteratorFrom | [1–7](proved-iteratorFrom-1.md) | 7 | 14 |
| iteratorFromArray | [1–4](proved-iteratorFromArray-1.md) | 4 | 8 |
| iteratorGuard | [1–40](proved-iteratorGuard-1.md) | 40 | 80 |
| iteratorGuardArray | [1–8](proved-iteratorGuardArray-1.md) | 8 | 16 |
| iteratorGuestHelper | [1–1](proved-iteratorGuestHelper-1.md) | 1 | 2 |
| iteratorGuestLazy | [1–1](proved-iteratorGuestLazy-1.md) | 1 | 2 |
| iteratorHTMLDDA | [1–3](proved-iteratorHTMLDDA-1.md) | 3 | 6 |
| iteratorHTMLDDAFilter | [1–1](proved-iteratorHTMLDDAFilter-1.md) | 1 | 2 |
| iteratorIndexed | [1–18](proved-iteratorIndexed-1.md) | 18 | 36 |
| iteratorInner | [1–4](proved-iteratorInner-1.md) | 4 | 8 |
| iteratorInnerThrow | [1–3](proved-iteratorInnerThrow-1.md) | 3 | 6 |
| iteratorInputs | [1–16](proved-iteratorInputs-1.md) | 16 | 32 |
| iteratorInvalidInner | [1–1](proved-iteratorInvalidInner-1.md) | 1 | 2 |
| iteratorLazy | [1–4](proved-iteratorLazy-1.md) | 4 | 8 |
| iteratorLimit | [1–1](proved-iteratorLimit-1.md) | 1 | 2 |
| iteratorLimitArray | [1–2](proved-iteratorLimitArray-1.md) | 2 | 4 |
| iteratorLimits | [1–2](proved-iteratorLimits-1.md) | 2 | 4 |
| iteratorLineage | [1–2](proved-iteratorLineage-1.md) | 2 | 4 |
| iteratorLive | [1–5](proved-iteratorLive-1.md) | 5 | 10 |
| iteratorLocate | [1–4](proved-iteratorLocate-1.md) | 4 | 8 |
| iteratorMap | [1–6](proved-iteratorMap-1.md) | 6 | 12 |
| iteratorMapSloppy | [1–2](proved-iteratorMapSloppy-1.md) | 2 | 2 |
| iteratorMapStrict | [1–2](proved-iteratorMapStrict-1.md) | 2 | 2 |
| iteratorMapped | [1–5](proved-iteratorMapped-1.md) | 5 | 10 |
| iteratorMembers | [1–1](proved-iteratorMembers-1.md) | 1 | 2 |
| iteratorMembersProperties | [1–13](proved-iteratorMembersProperties-1.md) | 13 | 26 |
| iteratorMetadata | [1–4](proved-iteratorMetadata-1.md) | 4 | 8 |
| iteratorMethodChain | [1–1](proved-iteratorMethodChain-1.md) | 1 | 2 |
| iteratorMethodPair | [1–1](proved-iteratorMethodPair-1.md) | 1 | 2 |
| iteratorMethodView | [1–1](proved-iteratorMethodView-1.md) | 1 | 2 |
| iteratorMutate | [1–6](proved-iteratorMutate-1.md) | 6 | 12 |
| iteratorNested | [1–6](proved-iteratorNested-1.md) | 6 | 12 |
| iteratorNestedResume | [1–3](proved-iteratorNestedResume-1.md) | 3 | 6 |
| iteratorObserver | [1–3](proved-iteratorObserver-1.md) | 3 | 6 |
| iteratorPass | [1–2](proved-iteratorPass-1.md) | 2 | 4 |
| iteratorPlan | [1–88](proved-iteratorPlan-1.md) | 88 | 176 |
| iteratorProperty | [1–7](proved-iteratorProperty-1.md) | 7 | 14 |
| iteratorProps | [1–6](proved-iteratorProps-1.md) | 6 | 12 |
| iteratorProxyBatch | [1–1](proved-iteratorProxyBatch-1.md) | 1 | 2 |
| iteratorProxyCounter | [1–6](proved-iteratorProxyCounter-1.md) | 6 | 12 |
| iteratorProxyField | [1–1](proved-iteratorProxyField-1.md) | 1 | 2 |
| iteratorProxyMap | [1–3](proved-iteratorProxyMap-1.md) | 3 | 6 |
| iteratorProxyValue | [1–6](proved-iteratorProxyValue-1.md) | 6 | 12 |
| iteratorQuota | [1–5](proved-iteratorQuota-1.md) | 5 | 10 |
| iteratorRealmError | [1–5](proved-iteratorRealmError-1.md) | 5 | 10 |
| iteratorRealmResult | [1–2](proved-iteratorRealmResult-1.md) | 2 | 4 |
| iteratorReentry | [1–1](proved-iteratorReentry-1.md) | 1 | 2 |
| iteratorRegrow | [1–3](proved-iteratorRegrow-1.md) | 3 | 6 |
| iteratorRelay | [1–2](proved-iteratorRelay-1.md) | 2 | 4 |
| iteratorRelayNested | [1–1](proved-iteratorRelayNested-1.md) | 1 | 2 |
| iteratorRelease | [1–6](proved-iteratorRelease-1.md) | 6 | 12 |
| iteratorResize | [1–6](proved-iteratorResize-1.md) | 6 | 12 |
| iteratorResizeCallback | [1–22](proved-iteratorResizeCallback-1.md) | 22 | 44 |
| iteratorResizeEdit | [1–3](proved-iteratorResizeEdit-1.md) | 3 | 6 |
| iteratorResizeSlice | [1–2](proved-iteratorResizeSlice-1.md) | 2 | 4 |
| iteratorResultCopy | [1–2](proved-iteratorResultCopy-1.md) | 2 | 4 |
| iteratorResume | [1–17](proved-iteratorResume-1.md) | 17 | 34 |
| iteratorSavedSlice | [1–1](proved-iteratorSavedSlice-1.md) | 1 | 2 |
| iteratorScope | [1–4](proved-iteratorScope-1.md) | 4 | 8 |
| iteratorSearch | [1–5](proved-iteratorSearch-1.md) | 5 | 10 |
| iteratorShape | [1–31](proved-iteratorShape-1.md) | 31 | 62 |
| iteratorStable | [1–6](proved-iteratorStable-1.md) | 6 | 12 |
| iteratorStableArray | [1–5](proved-iteratorStableArray-1.md) | 5 | 10 |
| iteratorStream | [1–65](proved-iteratorStream-1.md) | 65 | 130 |
| iteratorStreamArray | [1–4](proved-iteratorStreamArray-1.md) | 4 | 8 |
| iteratorSurface | [1–39](proved-iteratorSurface-1.md) | 39 | 78 |
| iteratorSymbolWrite | [1–1](proved-iteratorSymbolWrite-1.md) | 1 | 2 |
| iteratorTrace | [1–51](proved-iteratorTrace-1.md) | 51 | 102 |
| iteratorTrap | [1–5](proved-iteratorTrap-1.md) | 5 | 10 |
| jsonArrayExit | [1–2](proved-jsonArrayExit-1.md) | 2 | 4 |
| jsonBigInt | [1–3](proved-jsonBigInt-1.md) | 3 | 6 |
| jsonBigIntRealm | [1–1](proved-jsonBigIntRealm-1.md) | 1 | 2 |
| jsonCallback | [1–8](proved-jsonCallback-1.md) | 8 | 16 |
| jsonCoercion | [1–2](proved-jsonCoercion-1.md) | 2 | 4 |
| jsonControlLoop | [1–10](proved-jsonControlLoop-1.md) | 10 | 20 |
| jsonDirect | [1–34](proved-jsonDirect-1.md) | 34 | 68 |
| jsonForwardAppend | [1–1](proved-jsonForwardAppend-1.md) | 1 | 2 |
| jsonForwardReplace | [1–1](proved-jsonForwardReplace-1.md) | 1 | 2 |
| jsonGetter | [1–1](proved-jsonGetter-1.md) | 1 | 2 |
| jsonGetterOrder | [1–2](proved-jsonGetterOrder-1.md) | 2 | 4 |
| jsonHookArguments | [1–1](proved-jsonHookArguments-1.md) | 1 | 2 |
| jsonIgnoredKeys | [1–1](proved-jsonIgnoredKeys-1.md) | 1 | 2 |
| jsonInherited | [1–2](proved-jsonInherited-1.md) | 2 | 4 |
| jsonLocked | [1–4](proved-jsonLocked-1.md) | 4 | 8 |
| jsonMember | [1–2](proved-jsonMember-1.md) | 2 | 4 |
| jsonNamespace | [1–3](proved-jsonNamespace-1.md) | 3 | 6 |
| jsonNonHook | [1–1](proved-jsonNonHook-1.md) | 1 | 2 |
| jsonRaw | [1–2](proved-jsonRaw-1.md) | 2 | 4 |
| jsonRawBrand | [1–1](proved-jsonRawBrand-1.md) | 1 | 2 |
| jsonRawRoundTrip | [1–1](proved-jsonRawRoundTrip-1.md) | 1 | 2 |
| jsonRawShape | [1–1](proved-jsonRawShape-1.md) | 1 | 2 |
| jsonRawWrite | [1–1](proved-jsonRawWrite-1.md) | 1 | 2 |
| jsonReplacerAppend | [1–1](proved-jsonReplacerAppend-1.md) | 1 | 2 |
| jsonReplacerArguments | [1–1](proved-jsonReplacerArguments-1.md) | 1 | 2 |
| jsonReplacerHolder | [1–1](proved-jsonReplacerHolder-1.md) | 1 | 2 |
| jsonReplacerSwitch | [1–1](proved-jsonReplacerSwitch-1.md) | 1 | 2 |
| jsonReviver | [1–1](proved-jsonReviver-1.md) | 1 | 2 |
| jsonReviverOrder | [1–1](proved-jsonReviverOrder-1.md) | 1 | 2 |
| jsonSourceContainer | [1–2](proved-jsonSourceContainer-1.md) | 2 | 4 |
| jsonSourceScalar | [1–1](proved-jsonSourceScalar-1.md) | 1 | 2 |
| jsonStringEscapes | [1–1](proved-jsonStringEscapes-1.md) | 1 | 2 |
| jsonStringMethods | [1–12](proved-jsonStringMethods-1.md) | 12 | 24 |
| jsonStringNumber | [1–1](proved-jsonStringNumber-1.md) | 1 | 2 |
| jsonStringProxy | [1–6](proved-jsonStringProxy-1.md) | 6 | 12 |
| jsonStringProxyRealm | [1–1](proved-jsonStringProxyRealm-1.md) | 1 | 2 |
| jsonStringify | [1–18](proved-jsonStringify-1.md) | 18 | 36 |
| jsonTrap | [1–8](proved-jsonTrap-1.md) | 8 | 16 |
| jsonVisibility | [1–1](proved-jsonVisibility-1.md) | 1 | 2 |
| jsonWrapper | [1–1](proved-jsonWrapper-1.md) | 1 | 2 |
| jumpBlock | [1–4](proved-jumpBlock-1.md) | 4 | 8 |
| jumpCatch | [1–4](proved-jumpCatch-1.md) | 4 | 8 |
| jumpEval | [1–2](proved-jumpEval-1.md) | 2 | 4 |
| jumpGroup | [1–2](proved-jumpGroup-1.md) | 2 | 4 |
| jumpLet | [1–7](proved-jumpLet-1.md) | 7 | 14 |
| jumpLine | [1–2](proved-jumpLine-1.md) | 2 | 4 |
| jumpSum | [1–2](proved-jumpSum-1.md) | 2 | 4 |
| keyIteration | [1–29](proved-keyIteration-1.md) | 29 | 58 |
| keyOperand | [1–24](proved-keyOperand-1.md) | 24 | 48 |
| keySequence | [1–11](proved-keySequence-1.md) | 11 | 22 |
| keyedAdder | [1–21](proved-keyedAdder-1.md) | 21 | 42 |
| keyedAdderArray | [1–2](proved-keyedAdderArray-1.md) | 2 | 4 |
| keyedBrand | [1–187](proved-keyedBrand-1.md) | 187 | 374 |
| keyedCombine | [1–18](proved-keyedCombine-1.md) | 18 | 36 |
| keyedCombineArray | [1–41](proved-keyedCombineArray-1.md) | 41 | 82 |
| keyedConstructor | [1–22](proved-keyedConstructor-1.md) | 22 | 44 |
| keyedEach | [1–27](proved-keyedEach-1.md) | 27 | 54 |
| keyedEachSloppy | [1–2](proved-keyedEachSloppy-1.md) | 2 | 2 |
| keyedEachStrict | [1–2](proved-keyedEachStrict-1.md) | 2 | 2 |
| keyedEffects | [1–2](proved-keyedEffects-1.md) | 2 | 4 |
| keyedEffectsArray | [1–14](proved-keyedEffectsArray-1.md) | 14 | 28 |
| keyedExtras | [1–3](proved-keyedExtras-1.md) | 3 | 6 |
| keyedExtrasArray | [1–1](proved-keyedExtrasArray-1.md) | 1 | 2 |
| keyedExtrasDynamic | [1–2](proved-keyedExtrasDynamic-1.md) | 2 | 4 |
| keyedGroup | [1–18](proved-keyedGroup-1.md) | 18 | 36 |
| keyedGroupArray | [1–10](proved-keyedGroupArray-1.md) | 10 | 20 |
| keyedGroupStrict | [1–2](proved-keyedGroupStrict-1.md) | 2 | 2 |
| keyedInsert | [1–19](proved-keyedInsert-1.md) | 19 | 38 |
| keyedInsertConstructors | [1–4](proved-keyedInsertConstructors-1.md) | 4 | 8 |
| keyedInsertProperties | [1–8](proved-keyedInsertProperties-1.md) | 8 | 16 |
| keyedIterator | [1–16](proved-keyedIterator-1.md) | 16 | 32 |
| keyedLike | [1–11](proved-keyedLike-1.md) | 11 | 22 |
| keyedLikeArray | [1–16](proved-keyedLikeArray-1.md) | 16 | 32 |
| keyedRecord | [1–56](proved-keyedRecord-1.md) | 56 | 112 |
| keyedRequest | [1–33](proved-keyedRequest-1.md) | 33 | 66 |
| keyedRequestStrict | [1–2](proved-keyedRequestStrict-1.md) | 2 | 2 |
| keyedResume | [1–16](proved-keyedResume-1.md) | 16 | 32 |
| keyedResumeMetadata | [1–6](proved-keyedResumeMetadata-1.md) | 6 | 12 |
| keyedShape | [1–8](proved-keyedShape-1.md) | 8 | 16 |
| keyedShapeConstructors | [1–6](proved-keyedShapeConstructors-1.md) | 6 | 12 |
| keyedShapeProperties | [1–12](proved-keyedShapeProperties-1.md) | 12 | 24 |
| keyedTable | [1–104](proved-keyedTable-1.md) | 104 | 208 |
| keyedValid | [1–2](proved-keyedValid-1.md) | 2 | 4 |
| keyedValidNaN | [1–2](proved-keyedValidNaN-1.md) | 2 | 4 |
| labelAwait | [1–2](proved-labelAwait-1.md) | 2 | 4 |
| labelBreak | [1–1](proved-labelBreak-1.md) | 1 | 2 |
| labelYield | [1–2](proved-labelYield-1.md) | 2 | 2 |
| languageWords | [1–23](proved-languageWords-1.md) | 23 | 46 |
| languageWordsSloppy | [1–7](proved-languageWordsSloppy-1.md) | 7 | 7 |
| legacyAccessors | [1–38](proved-legacyAccessors-1.md) | 38 | 76 |
| legacyAccessorsHelper | [1–16](proved-legacyAccessorsHelper-1.md) | 16 | 32 |
| legacyCaller | [1–2](proved-legacyCaller-1.md) | 2 | 2 |
| lengthOperand | [1–14](proved-lengthOperand-1.md) | 14 | 28 |
| letLine | [1–4](proved-letLine-1.md) | 4 | 4 |
| letLoop | [1–2](proved-letLoop-1.md) | 2 | 2 |
| lexicalCapture | [1–3](proved-lexicalCapture-1.md) | 3 | 6 |
| lexicalDirectSloppy | [1–1](proved-lexicalDirectSloppy-1.md) | 1 | 1 |
| lexicalDynamic | [1–7](proved-lexicalDynamic-1.md) | 7 | 14 |
| lexicalDynamicStrict | [1–2](proved-lexicalDynamicStrict-1.md) | 2 | 2 |
| lexicalErrors | [1–50](proved-lexicalErrors-1.md) | 50 | 99 |
| lexicalFor | [1–5](proved-lexicalFor-1.md) | 5 | 10 |
| lexicalInit | [1–17](proved-lexicalInit-1.md) | 17 | 34 |
| lexicalNamesSloppy | [1–3](proved-lexicalNamesSloppy-1.md) | 3 | 3 |
| lexicalShadow | [1–4](proved-lexicalShadow-1.md) | 4 | 8 |
| lexicalSwitch | [1–6](proved-lexicalSwitch-1.md) | 6 | 12 |
| lexicalUpdate | [1–3](proved-lexicalUpdate-1.md) | 3 | 6 |
| lineBreaks | [1–15](proved-lineBreaks-1.md) | 15 | 30 |
| lineEval | [1–9](proved-lineEval-1.md) | 9 | 18 |
| lineKeyword | [1–5](proved-lineKeyword-1.md) | 5 | 10 |
| lineKeywordIntrinsic | [1–1](proved-lineKeywordIntrinsic-1.md) | 1 | 2 |
| listActuals | [1–3](proved-listActuals-1.md) | 3 | 6 |
| literalBigInt | [1–1](proved-literalBigInt-1.md) | 1 | 2 |
| literalCopy | [1–4](proved-literalCopy-1.md) | 4 | 8 |
| literalCopyProperty | [1–2](proved-literalCopyProperty-1.md) | 2 | 4 |
| literalKeys | [1–6](proved-literalKeys-1.md) | 6 | 12 |
| literalKeysSloppy | [1–6](proved-literalKeysSloppy-1.md) | 6 | 6 |
| literalMethod | [1–14](proved-literalMethod-1.md) | 14 | 28 |
| literalMethodSloppy | [1–11](proved-literalMethodSloppy-1.md) | 11 | 11 |
| literalParamsSloppy | [1–4](proved-literalParamsSloppy-1.md) | 4 | 4 |
| literalProto | [1–4](proved-literalProto-1.md) | 4 | 8 |
| literalSpace | [1–25](proved-literalSpace-1.md) | 25 | 50 |
| literalSuper | [1–8](proved-literalSuper-1.md) | 8 | 16 |
| literalWithSloppy | [1–2](proved-literalWithSloppy-1.md) | 2 | 2 |
| longLiteral | [1–2](proved-longLiteral-1.md) | 2 | 4 |
| loopExit | [1–12](proved-loopExit-1.md) | 12 | 24 |
| mathAngle | [1–4](proved-mathAngle-1.md) | 4 | 8 |
| mathDual | [1–2](proved-mathDual-1.md) | 2 | 4 |
| mathExact | [1–103](proved-mathExact-1.md) | 103 | 206 |
| mathGather | [1–7](proved-mathGather-1.md) | 7 | 14 |
| mathHalf | [1–1](proved-mathHalf-1.md) | 1 | 2 |
| mathNaN | [1–3](proved-mathNaN-1.md) | 3 | 6 |
| mathRandom | [1–1](proved-mathRandom-1.md) | 1 | 2 |
| mathRound | [1–1](proved-mathRound-1.md) | 1 | 2 |
| mathScalar | [1–4](proved-mathScalar-1.md) | 4 | 8 |
| mathSqrt | [1–1](proved-mathSqrt-1.md) | 1 | 2 |
| memberIdentifier | [1–49](proved-memberIdentifier-1.md) | 49 | 98 |
| methodBuiltin | [1–3](proved-methodBuiltin-1.md) | 3 | 6 |
| methodBuiltin26 | [1–3](proved-methodBuiltin26-1.md) | 3 | 6 |
| methodConstructors | [1–2](proved-methodConstructors-1.md) | 2 | 4 |
| methodReadonly | [1–21](proved-methodReadonly-1.md) | 21 | 42 |
| methodTraitProbe | [1–2](proved-methodTraitProbe-1.md) | 2 | 4 |
| methodTraits | [1–100](proved-methodTraits-1.md) | 100 | 200 |
| moduleAsync | [1–13](proved-moduleAsync-1.md) | 13 | 13 |
| moduleAsyncDynamic | [1–16](proved-moduleAsyncDynamic-1.md) | 16 | 16 |
| moduleAsyncDynamicMeta | [1–1](proved-moduleAsyncDynamicMeta-1.md) | 1 | 1 |
| moduleAsyncDynamicOnce | [1–1](proved-moduleAsyncDynamicOnce-1.md) | 1 | 1 |
| moduleAsyncForOfUsingDraft | [1–1](proved-moduleAsyncForOfUsingDraft-1.md) | 1 | 1 |
| moduleAsyncJSON | [1–1](proved-moduleAsyncJSON-1.md) | 1 | 1 |
| moduleAsyncKeys | [1–9](proved-moduleAsyncKeys-1.md) | 9 | 9 |
| moduleAsyncLoop | [1–1](proved-moduleAsyncLoop-1.md) | 1 | 1 |
| moduleAsyncOrder | [1–1](proved-moduleAsyncOrder-1.md) | 1 | 1 |
| moduleAsyncReuse | [1–1](proved-moduleAsyncReuse-1.md) | 1 | 1 |
| moduleAsyncSpace | [1–2](proved-moduleAsyncSpace-1.md) | 2 | 2 |
| moduleAsyncThen | [1–12](proved-moduleAsyncThen-1.md) | 12 | 12 |
| moduleAsyncTicks | [1–2](proved-moduleAsyncTicks-1.md) | 2 | 2 |
| moduleAsyncTree | [1–6](proved-moduleAsyncTree-1.md) | 6 | 6 |
| moduleAwait | [1–204](proved-moduleAwait-1.md) | 204 | 204 |
| moduleAwaitExports | [1–1](proved-moduleAwaitExports-1.md) | 1 | 1 |
| moduleBindings | [1–14](proved-moduleBindings-1.md) | 14 | 14 |
| moduleBytes | [1–5](proved-moduleBytes-1.md) | 5 | 5 |
| moduleCache | [1–3](proved-moduleCache-1.md) | 3 | 3 |
| moduleCatch | [1–1](proved-moduleCatch-1.md) | 1 | 1 |
| moduleChain | [1–1](proved-moduleChain-1.md) | 1 | 1 |
| moduleDeclaration | [1–1](proved-moduleDeclaration-1.md) | 1 | 1 |
| moduleDeferred | [1–67](proved-moduleDeferred-1.md) | 67 | 67 |
| moduleDeferredAsync | [1–4](proved-moduleDeferredAsync-1.md) | 4 | 4 |
| moduleDeferredCoordination | [1–2](proved-moduleDeferredCoordination-1.md) | 2 | 2 |
| moduleDeferredCycle | [1–4](proved-moduleDeferredCycle-1.md) | 4 | 4 |
| moduleDeferredCycleAsync | [1–1](proved-moduleDeferredCycleAsync-1.md) | 1 | 1 |
| moduleDeferredExotic | [1–1](proved-moduleDeferredExotic-1.md) | 1 | 1 |
| moduleDeferredJSON | [1–1](proved-moduleDeferredJSON-1.md) | 1 | 1 |
| moduleDeferredMissing | [1–1](proved-moduleDeferredMissing-1.md) | 1 | 1 |
| moduleDeferredOrder | [1–3](proved-moduleDeferredOrder-1.md) | 3 | 3 |
| moduleDeferredPrivate | [1–1](proved-moduleDeferredPrivate-1.md) | 1 | 1 |
| moduleDeferredReject | [1–2](proved-moduleDeferredReject-1.md) | 2 | 2 |
| moduleDeferredSyntax | [1–2](proved-moduleDeferredSyntax-1.md) | 2 | 2 |
| moduleDeferredTag | [1–1](proved-moduleDeferredTag-1.md) | 1 | 1 |
| moduleDeferredThrow | [1–1](proved-moduleDeferredThrow-1.md) | 1 | 1 |
| moduleDfs | [1–1](proved-moduleDfs-1.md) | 1 | 1 |
| moduleErrors | [1–205](proved-moduleErrors-1.md) | 205 | 205 |
| moduleGlobal | [1–19](proved-moduleGlobal-1.md) | 19 | 19 |
| moduleHashbang | [1–1](proved-moduleHashbang-1.md) | 1 | 1 |
| moduleHelper | [1–1](proved-moduleHelper-1.md) | 1 | 1 |
| moduleImportCatch | [1–1](proved-moduleImportCatch-1.md) | 1 | 1 |
| moduleImportFailure | [1–1](proved-moduleImportFailure-1.md) | 1 | 1 |
| moduleJSON | [1–6](proved-moduleJSON-1.md) | 6 | 6 |
| moduleJSONProperty | [1–3](proved-moduleJSONProperty-1.md) | 3 | 3 |
| moduleLive | [1–69](proved-moduleLive-1.md) | 69 | 69 |
| moduleLocal | [1–4](proved-moduleLocal-1.md) | 4 | 4 |
| moduleMeta | [1–10](proved-moduleMeta-1.md) | 10 | 10 |
| moduleNames | [1–10](proved-moduleNames-1.md) | 10 | 10 |
| moduleNamespace | [1–32](proved-moduleNamespace-1.md) | 32 | 32 |
| moduleNoDone | [1–1](proved-moduleNoDone-1.md) | 1 | 1 |
| moduleObject | [1–3](proved-moduleObject-1.md) | 3 | 3 |
| moduleOverlap | [1–1](proved-moduleOverlap-1.md) | 1 | 1 |
| moduleResourceHook | [1–3](proved-moduleResourceHook-1.md) | 3 | 3 |
| moduleResourceScope | [1–5](proved-moduleResourceScope-1.md) | 5 | 5 |
| moduleRuntime | [1–8](proved-moduleRuntime-1.md) | 8 | 8 |
| moduleSchedule | [1–1](proved-moduleSchedule-1.md) | 1 | 1 |
| moduleScheduleCycle | [1–1](proved-moduleScheduleCycle-1.md) | 1 | 1 |
| moduleShadow | [1–4](proved-moduleShadow-1.md) | 4 | 4 |
| moduleSourceExport | [1–2](proved-moduleSourceExport-1.md) | 2 | 2 |
| moduleSourceRealm | [1–3](proved-moduleSourceRealm-1.md) | 3 | 3 |
| moduleSourceRealmHelper | [1–5](proved-moduleSourceRealmHelper-1.md) | 5 | 5 |
| moduleText | [1–5](proved-moduleText-1.md) | 5 | 5 |
| moduleThenExports | [1–1](proved-moduleThenExports-1.md) | 1 | 1 |
| namedScopeSloppy | [1–6](proved-namedScopeSloppy-1.md) | 6 | 6 |
| namedScopeStrict | [1–6](proved-namedScopeStrict-1.md) | 6 | 6 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| newCapture | [1–4](proved-newCapture-1.md) | 4 | 8 |
| newCaptureRealm | [1–1](proved-newCaptureRealm-1.md) | 1 | 2 |
| numberBoxed | [1–1](proved-numberBoxed-1.md) | 1 | 2 |
| numberFormat | [1–37](proved-numberFormat-1.md) | 37 | 74 |
| numberGlobals | [1–2](proved-numberGlobals-1.md) | 2 | 4 |
| numberGlobalsSloppy | [1–3](proved-numberGlobalsSloppy-1.md) | 3 | 3 |
| numberHooks | [1–3](proved-numberHooks-1.md) | 3 | 6 |
| numberRadix | [1–79](proved-numberRadix-1.md) | 79 | 158 |
| numberRange | [1–1](proved-numberRange-1.md) | 1 | 2 |
| numberRangeHelper | [1–1](proved-numberRangeHelper-1.md) | 1 | 2 |
| numberSpelling | [1–7](proved-numberSpelling-1.md) | 7 | 14 |
| numberSurface | [1–13](proved-numberSurface-1.md) | 13 | 26 |
| numberSurfaceHelper | [1–14](proved-numberSurfaceHelper-1.md) | 14 | 28 |
| numeral | [1–98](proved-numeral-1.md) | 98 | 196 |
| numeralEval | [1–1](proved-numeralEval-1.md) | 1 | 1 |
| numeralSloppy | [1–2](proved-numeralSloppy-1.md) | 2 | 2 |
| numericBinding | [1–9](proved-numericBinding-1.md) | 9 | 18 |
| numericBindingProperty | [1–4](proved-numericBindingProperty-1.md) | 4 | 8 |
| numericGlobals | [1–15](proved-numericGlobals-1.md) | 15 | 30 |
| numericGuards | [1–20](proved-numericGuards-1.md) | 20 | 40 |
| numericHooks | [1–3](proved-numericHooks-1.md) | 3 | 6 |
| numericInput | [1–3](proved-numericInput-1.md) | 3 | 6 |
| numericInputNaN | [1–1](proved-numericInputNaN-1.md) | 1 | 2 |
| numericPrefix | [1–51](proved-numericPrefix-1.md) | 51 | 102 |
| numericSpaces | [1–5](proved-numericSpaces-1.md) | 5 | 10 |
| numericUnits | [1–1](proved-numericUnits-1.md) | 1 | 2 |
| numericWrappers | [1–11](proved-numericWrappers-1.md) | 11 | 22 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| objectAttributes | [1–2](proved-objectAttributes-1.md) | 2 | 4 |
| objectAttributesSloppy | [1–2](proved-objectAttributesSloppy-1.md) | 2 | 2 |
| objectBox | [1–69](proved-objectBox-1.md) | 69 | 138 |
| objectCreate | [1–66](proved-objectCreate-1.md) | 66 | 132 |
| objectCreateHelper | [1–1](proved-objectCreateHelper-1.md) | 1 | 2 |
| objectCreateTail | [1–1](proved-objectCreateTail-1.md) | 1 | 2 |
| objectDefaults | [1–18](proved-objectDefaults-1.md) | 18 | 36 |
| objectIdentity | [1–9](proved-objectIdentity-1.md) | 9 | 18 |
| objectLineage | [1–57](proved-objectLineage-1.md) | 57 | 114 |
| objectLiteral | [1–36](proved-objectLiteral-1.md) | 36 | 72 |
| objectLiteralProperties | [1–3](proved-objectLiteralProperties-1.md) | 3 | 6 |
| objectLocale | [1–7](proved-objectLocale-1.md) | 7 | 14 |
| objectLocaleHelper | [1–1](proved-objectLocaleHelper-1.md) | 1 | 2 |
| objectLocaleStrict | [1–2](proved-objectLocaleStrict-1.md) | 2 | 2 |
| objectPreventGrowth | [1–1](proved-objectPreventGrowth-1.md) | 1 | 2 |
| objectPrototypeCall | [1–2](proved-objectPrototypeCall-1.md) | 2 | 4 |
| objectTag | [1–37](proved-objectTag-1.md) | 37 | 74 |
| operatorBoxes | [1–2](proved-operatorBoxes-1.md) | 2 | 4 |
| operatorBoxesDynamic | [1–1](proved-operatorBoxesDynamic-1.md) | 1 | 2 |
| operatorClock | [1–1](proved-operatorClock-1.md) | 1 | 2 |
| operatorEval | [1–3](proved-operatorEval-1.md) | 3 | 6 |
| operatorGroups | [1–39](proved-operatorGroups-1.md) | 39 | 78 |
| operatorHooks | [1–8](proved-operatorHooks-1.md) | 8 | 16 |
| operatorReference | [1–2](proved-operatorReference-1.md) | 2 | 4 |
| operatorSequence | [1–12](proved-operatorSequence-1.md) | 12 | 24 |
| operatorTables | [1–46](proved-operatorTables-1.md) | 46 | 92 |
| operatorTypeof | [1–8](proved-operatorTypeof-1.md) | 8 | 16 |
| operatorTypeofFunction | [1–1](proved-operatorTypeofFunction-1.md) | 1 | 2 |
| optionalLoop | [1–5](proved-optionalLoop-1.md) | 5 | 10 |
| ordinaryAlias | [1–15](proved-ordinaryAlias-1.md) | 15 | 30 |
| ordinaryAliasSloppy | [1–2](proved-ordinaryAliasSloppy-1.md) | 2 | 2 |
| ordinaryArguments | [1–8](proved-ordinaryArguments-1.md) | 8 | 16 |
| ordinaryArgumentsSloppy | [1–16](proved-ordinaryArgumentsSloppy-1.md) | 16 | 16 |
| ordinaryComparator | [1–1](proved-ordinaryComparator-1.md) | 1 | 2 |
| ordinaryCompute | [1–12](proved-ordinaryCompute-1.md) | 12 | 24 |
| ordinaryDynamic | [1–1](proved-ordinaryDynamic-1.md) | 1 | 2 |
| ordinaryDynamicSloppy | [1–5](proved-ordinaryDynamicSloppy-1.md) | 5 | 5 |
| ordinaryDynamicStrict | [1–2](proved-ordinaryDynamicStrict-1.md) | 2 | 2 |
| ordinaryNew | [1–13](proved-ordinaryNew-1.md) | 13 | 26 |
| ordinaryNewProperty | [1–2](proved-ordinaryNewProperty-1.md) | 2 | 4 |
| ordinaryParameterSloppy | [1–12](proved-ordinaryParameterSloppy-1.md) | 12 | 12 |
| ordinaryResolution | [1–21](proved-ordinaryResolution-1.md) | 21 | 42 |
| ordinaryResolutionSloppy | [1–3](proved-ordinaryResolutionSloppy-1.md) | 3 | 3 |
| ordinaryReturn | [1–16](proved-ordinaryReturn-1.md) | 16 | 32 |
| ordinaryReturnSloppy | [1–1](proved-ordinaryReturnSloppy-1.md) | 1 | 1 |
| ordinarySine | [1–1](proved-ordinarySine-1.md) | 1 | 2 |
| ordinaryWithSloppy | [1–12](proved-ordinaryWithSloppy-1.md) | 12 | 12 |
| ownCheck | [1–100](proved-ownCheck-1.md) | 100 | 200 |
| parameterScope | [1–40](proved-parameterScope-1.md) | 40 | 80 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| preventAbrupt | [1–6](proved-preventAbrupt-1.md) | 6 | 12 |
| primitiveConstructor | [1–2](proved-primitiveConstructor-1.md) | 2 | 4 |
| primitiveDescriptor | [1–29](proved-primitiveDescriptor-1.md) | 29 | 58 |
| primitiveNew | [1–1](proved-primitiveNew-1.md) | 1 | 2 |
| primitiveProto | [1–30](proved-primitiveProto-1.md) | 30 | 60 |
| privateGenerator | [1–8](proved-privateGenerator-1.md) | 8 | 16 |
| privateGeneratorProperties | [1–44](proved-privateGeneratorProperties-1.md) | 44 | 88 |
| privateScope | [1–95](proved-privateScope-1.md) | 95 | 190 |
| promiseBarrier | [1–19](proved-promiseBarrier-1.md) | 19 | 38 |
| promiseBarrierHelper | [1–9](proved-promiseBarrierHelper-1.md) | 9 | 18 |
| promiseBirth | [1–7](proved-promiseBirth-1.md) | 7 | 12 |
| promiseCallable | [1–27](proved-promiseCallable-1.md) | 27 | 54 |
| promiseCallableConstructor | [1–1](proved-promiseCallableConstructor-1.md) | 1 | 2 |
| promiseCallableProperty | [1–14](proved-promiseCallableProperty-1.md) | 14 | 28 |
| promiseDictionarySurfaceTry | [1–1](proved-promiseDictionarySurfaceTry-1.md) | 1 | 2 |
| promiseExecutor | [1–18](proved-promiseExecutor-1.md) | 18 | 36 |
| promiseFlow | [1–27](proved-promiseFlow-1.md) | 27 | 54 |
| promiseFollow | [1–4](proved-promiseFollow-1.md) | 4 | 8 |
| promiseIdentity | [1–2](proved-promiseIdentity-1.md) | 2 | 4 |
| promiseLift | [1–24](proved-promiseLift-1.md) | 24 | 48 |
| promiseLiftConstructor | [1–1](proved-promiseLiftConstructor-1.md) | 1 | 2 |
| promiseStatic | [1–37](proved-promiseStatic-1.md) | 37 | 74 |
| promiseSurface | [1–12](proved-promiseSurface-1.md) | 12 | 24 |
| promiseSurfaceConstructor | [1–1](proved-promiseSurfaceConstructor-1.md) | 1 | 2 |
| promiseSurfaceHelper | [1–8](proved-promiseSurfaceHelper-1.md) | 8 | 16 |
| promiseTail | [1–1](proved-promiseTail-1.md) | 1 | 2 |
| promiseTry | [1–5](proved-promiseTry-1.md) | 5 | 10 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| propertyEscapes | [1–362](proved-propertyEscapes-1.md) | 362 | 724 |
| propertyNaN | [1–2](proved-propertyNaN-1.md) | 2 | 4 |
| protoRealm | [1–38](proved-protoRealm-1.md) | 38 | 76 |
| protocolConstructor | [1–6](proved-protocolConstructor-1.md) | 6 | 12 |
| protocolProperty | [1–16](proved-protocolProperty-1.md) | 16 | 32 |
| prototypeAccessor | [1–9](proved-prototypeAccessor-1.md) | 9 | 18 |
| prototypeAttributes | [1–3](proved-prototypeAttributes-1.md) | 3 | 6 |
| prototypeBoundary | [1–2](proved-prototypeBoundary-1.md) | 2 | 4 |
| prototypeBoundaryLegacy | [1–3](proved-prototypeBoundaryLegacy-1.md) | 3 | 6 |
| prototypeChain | [1–8](proved-prototypeChain-1.md) | 8 | 16 |
| prototypeChainHelper | [1–2](proved-prototypeChainHelper-1.md) | 2 | 4 |
| prototypeChange | [1–16](proved-prototypeChange-1.md) | 16 | 32 |
| prototypeGlobals | [1–18](proved-prototypeGlobals-1.md) | 18 | 36 |
| prototypeGuards | [1–2](proved-prototypeGuards-1.md) | 2 | 4 |
| prototypeGuardsHelper | [1–6](proved-prototypeGuardsHelper-1.md) | 6 | 12 |
| prototypeImmutable | [1–4](proved-prototypeImmutable-1.md) | 4 | 8 |
| prototypeInstance | [1–3](proved-prototypeInstance-1.md) | 3 | 6 |
| prototypeObservation | [1–16](proved-prototypeObservation-1.md) | 16 | 32 |
| prototypeObservationHelper | [1–4](proved-prototypeObservationHelper-1.md) | 4 | 8 |
| proxyCall | [1–17](proved-proxyCall-1.md) | 17 | 34 |
| proxyCallHelper | [1–5](proved-proxyCallHelper-1.md) | 5 | 10 |
| proxyCreate | [1–33](proved-proxyCreate-1.md) | 33 | 66 |
| proxyCreateConstructor | [1–2](proved-proxyCreateConstructor-1.md) | 2 | 4 |
| proxyCreateProperty | [1–2](proved-proxyCreateProperty-1.md) | 2 | 4 |
| proxyDelegate | [1–4](proved-proxyDelegate-1.md) | 4 | 8 |
| proxyDelegateArray | [1–2](proved-proxyDelegateArray-1.md) | 2 | 4 |
| proxyEffects | [1–55](proved-proxyEffects-1.md) | 55 | 108 |
| proxyForward | [1–8](proved-proxyForward-1.md) | 8 | 16 |
| proxyInspect | [1–1](proved-proxyInspect-1.md) | 1 | 2 |
| proxyInspectArray | [1–1](proved-proxyInspectArray-1.md) | 1 | 2 |
| proxyInspectHelper | [1–7](proved-proxyInspectHelper-1.md) | 7 | 14 |
| proxyKeyOrder | [1–6](proved-proxyKeyOrder-1.md) | 6 | 12 |
| proxyLineage | [1–1](proved-proxyLineage-1.md) | 1 | 2 |
| proxyNames | [1–1](proved-proxyNames-1.md) | 1 | 2 |
| proxyNamesArray | [1–3](proved-proxyNamesArray-1.md) | 3 | 6 |
| proxyOrigin | [1–65](proved-proxyOrigin-1.md) | 65 | 130 |
| proxyOriginRealm | [1–32](proved-proxyOriginRealm-1.md) | 32 | 64 |
| proxyPrototype | [1–28](proved-proxyPrototype-1.md) | 28 | 56 |
| proxyQuery | [1–9](proved-proxyQuery-1.md) | 9 | 18 |
| proxyQueryArray | [1–1](proved-proxyQueryArray-1.md) | 1 | 2 |
| proxyRemove | [1–3](proved-proxyRemove-1.md) | 3 | 6 |
| proxyRemoveSloppy | [1–1](proved-proxyRemoveSloppy-1.md) | 1 | 1 |
| proxyRemoveStrict | [1–1](proved-proxyRemoveStrict-1.md) | 1 | 1 |
| proxyRevoke | [1–1](proved-proxyRevoke-1.md) | 1 | 1 |
| proxyUpdate | [1–5](proved-proxyUpdate-1.md) | 5 | 10 |
| proxyUpdateArray | [1–3](proved-proxyUpdateArray-1.md) | 3 | 6 |
| proxyWith | [1–17](proved-proxyWith-1.md) | 17 | 17 |
| proxyWithLog | [1–2](proved-proxyWithLog-1.md) | 2 | 2 |
| proxyWithProperty | [1–1](proved-proxyWithProperty-1.md) | 1 | 1 |
| radixAlphabet | [1–1](proved-radixAlphabet-1.md) | 1 | 2 |
| radixPoison | [1–1](proved-radixPoison-1.md) | 1 | 2 |
| rawErrors | [1–22](proved-rawErrors-1.md) | 22 | 22 |
| referenceAliases | [1–3](proved-referenceAliases-1.md) | 3 | 6 |
| referenceCounter | [1–5](proved-referenceCounter-1.md) | 5 | 10 |
| referenceDelete | [1–1](proved-referenceDelete-1.md) | 1 | 2 |
| referenceDeleteSloppy | [1–3](proved-referenceDeleteSloppy-1.md) | 3 | 3 |
| referenceFields | [1–8](proved-referenceFields-1.md) | 8 | 16 |
| referenceLineage | [1–5](proved-referenceLineage-1.md) | 5 | 10 |
| referenceMissing | [1–2](proved-referenceMissing-1.md) | 2 | 4 |
| referenceMissingStrict | [1–3](proved-referenceMissingStrict-1.md) | 3 | 3 |
| referencePrimitive | [1–2](proved-referencePrimitive-1.md) | 2 | 4 |
| referencePrimitiveRealm | [1–2](proved-referencePrimitiveRealm-1.md) | 2 | 4 |
| referenceUpdate | [1–7](proved-referenceUpdate-1.md) | 7 | 14 |
| referenceVoid | [1–8](proved-referenceVoid-1.md) | 8 | 16 |
| referenceVoidSloppy | [1–1](proved-referenceVoidSloppy-1.md) | 1 | 1 |
| reflectAbrupt | [1–31](proved-reflectAbrupt-1.md) | 31 | 62 |
| reflectConstruct | [1–1](proved-reflectConstruct-1.md) | 1 | 2 |
| reflectData | [1–18](proved-reflectData-1.md) | 18 | 36 |
| reflectDataCompare | [1–3](proved-reflectDataCompare-1.md) | 3 | 6 |
| reflectDataHelper | [1–1](proved-reflectDataHelper-1.md) | 1 | 2 |
| reflectExtensible | [1–3](proved-reflectExtensible-1.md) | 3 | 6 |
| reflectSetter | [1–3](proved-reflectSetter-1.md) | 3 | 6 |
| regExpAccessor | [1–3](proved-regExpAccessor-1.md) | 3 | 6 |
| regExpAlternative | [1–3](proved-regExpAlternative-1.md) | 3 | 6 |
| regExpArguments | [1–2](proved-regExpArguments-1.md) | 2 | 4 |
| regExpArity | [1–1](proved-regExpArity-1.md) | 1 | 2 |
| regExpArray | [1–138](proved-regExpArray-1.md) | 138 | 276 |
| regExpArrayTail | [1–2](proved-regExpArrayTail-1.md) | 2 | 4 |
| regExpArrayWatcher | [1–1](proved-regExpArrayWatcher-1.md) | 1 | 2 |
| regExpArrow | [1–2](proved-regExpArrow-1.md) | 2 | 4 |
| regExpAttributes | [1–9](proved-regExpAttributes-1.md) | 9 | 18 |
| regExpBehind | [1–2](proved-regExpBehind-1.md) | 2 | 4 |
| regExpBirth | [1–9](proved-regExpBirth-1.md) | 9 | 18 |
| regExpBorrow | [1–20](proved-regExpBorrow-1.md) | 20 | 40 |
| regExpBraced | [1–2](proved-regExpBraced-1.md) | 2 | 4 |
| regExpBufferQuantifier | [1–2](proved-regExpBufferQuantifier-1.md) | 2 | 4 |
| regExpBuilt | [1–16](proved-regExpBuilt-1.md) | 16 | 32 |
| regExpCallableResult | [1–1](proved-regExpCallableResult-1.md) | 1 | 2 |
| regExpCallback | [1–4](proved-regExpCallback-1.md) | 4 | 8 |
| regExpCaptureReset | [1–4](proved-regExpCaptureReset-1.md) | 4 | 8 |
| regExpCartesian | [1–1](proved-regExpCartesian-1.md) | 1 | 2 |
| regExpCaseProbe | [1–1](proved-regExpCaseProbe-1.md) | 1 | 2 |
| regExpCaseTable | [1–1](proved-regExpCaseTable-1.md) | 1 | 2 |
| regExpCell | [1–3](proved-regExpCell-1.md) | 3 | 6 |
| regExpCharacterClasses | [1–12](proved-regExpCharacterClasses-1.md) | 12 | 24 |
| regExpClassCapture | [1–1](proved-regExpClassCapture-1.md) | 1 | 2 |
| regExpCodePoint | [1–6](proved-regExpCodePoint-1.md) | 6 | 12 |
| regExpCoercion | [1–10](proved-regExpCoercion-1.md) | 10 | 20 |
| regExpCollect | [1–4](proved-regExpCollect-1.md) | 4 | 8 |
| regExpColumns | [1–3](proved-regExpColumns-1.md) | 3 | 6 |
| regExpCompare | [1–18](proved-regExpCompare-1.md) | 18 | 36 |
| regExpCompileAlias | [1–4](proved-regExpCompileAlias-1.md) | 4 | 8 |
| regExpCompileCoercion | [1–2](proved-regExpCompileCoercion-1.md) | 2 | 4 |
| regExpCompileCommit | [1–1](proved-regExpCompileCommit-1.md) | 1 | 2 |
| regExpCompileFlags | [1–1](proved-regExpCompileFlags-1.md) | 1 | 2 |
| regExpCompileGuard | [1–3](proved-regExpCompileGuard-1.md) | 3 | 6 |
| regExpCompileProperties | [1–1](proved-regExpCompileProperties-1.md) | 1 | 2 |
| regExpCompileSplit | [1–2](proved-regExpCompileSplit-1.md) | 2 | 4 |
| regExpCompileTraits | [1–3](proved-regExpCompileTraits-1.md) | 3 | 6 |
| regExpConsistency | [1–2](proved-regExpConsistency-1.md) | 2 | 4 |
| regExpContext | [1–81](proved-regExpContext-1.md) | 81 | 162 |
| regExpControl | [1–2](proved-regExpControl-1.md) | 2 | 4 |
| regExpCopy | [1–5](proved-regExpCopy-1.md) | 5 | 10 |
| regExpCount | [1–4](proved-regExpCount-1.md) | 4 | 8 |
| regExpCursor | [1–10](proved-regExpCursor-1.md) | 10 | 20 |
| regExpCursorStore | [1–1](proved-regExpCursorStore-1.md) | 1 | 2 |
| regExpCustom | [1–12](proved-regExpCustom-1.md) | 12 | 24 |
| regExpDelimiter | [1–11](proved-regExpDelimiter-1.md) | 11 | 22 |
| regExpDetached | [1–1](proved-regExpDetached-1.md) | 1 | 2 |
| regExpDirectional | [1–14](proved-regExpDirectional-1.md) | 14 | 28 |
| regExpDirectionalVar | [1–2](proved-regExpDirectionalVar-1.md) | 2 | 4 |
| regExpDollarSuffix | [1–1](proved-regExpDollarSuffix-1.md) | 1 | 2 |
| regExpDot | [1–4](proved-regExpDot-1.md) | 4 | 8 |
| regExpDuckApply | [1–1](proved-regExpDuckApply-1.md) | 1 | 2 |
| regExpDuckSearch | [1–1](proved-regExpDuckSearch-1.md) | 1 | 2 |
| regExpEscape | [1–8](proved-regExpEscape-1.md) | 8 | 16 |
| regExpEscapeLoop | [1–3](proved-regExpEscapeLoop-1.md) | 3 | 6 |
| regExpEscapeParts | [1–2](proved-regExpEscapeParts-1.md) | 2 | 4 |
| regExpEscapeType | [1–1](proved-regExpEscapeType-1.md) | 1 | 2 |
| regExpEvalInvalid | [1–1](proved-regExpEvalInvalid-1.md) | 1 | 2 |
| regExpEvalMath | [1–1](proved-regExpEvalMath-1.md) | 1 | 2 |
| regExpExecArguments | [1–1](proved-regExpExecArguments-1.md) | 1 | 2 |
| regExpExecColumns | [1–1](proved-regExpExecColumns-1.md) | 1 | 2 |
| regExpExecError | [1–5](proved-regExpExecError-1.md) | 5 | 10 |
| regExpExecFallback | [1–1](proved-regExpExecFallback-1.md) | 1 | 2 |
| regExpExecIdentity | [1–1](proved-regExpExecIdentity-1.md) | 1 | 2 |
| regExpExecMatrix | [1–1](proved-regExpExecMatrix-1.md) | 1 | 2 |
| regExpExecOrder | [1–1](proved-regExpExecOrder-1.md) | 1 | 2 |
| regExpExecReuse | [1–1](proved-regExpExecReuse-1.md) | 1 | 2 |
| regExpFactory | [1–1](proved-regExpFactory-1.md) | 1 | 2 |
| regExpFlagArgument | [1–1](proved-regExpFlagArgument-1.md) | 1 | 2 |
| regExpFlagEntries | [1–1](proved-regExpFlagEntries-1.md) | 1 | 2 |
| regExpFlagError | [1–4](proved-regExpFlagError-1.md) | 4 | 8 |
| regExpFlagHook | [1–1](proved-regExpFlagHook-1.md) | 1 | 2 |
| regExpFlagRows | [1–1](proved-regExpFlagRows-1.md) | 1 | 2 |
| regExpFlagSwap | [1–1](proved-regExpFlagSwap-1.md) | 1 | 2 |
| regExpFlagViews | [1–1](proved-regExpFlagViews-1.md) | 1 | 2 |
| regExpFold | [1–15](proved-regExpFold-1.md) | 15 | 30 |
| regExpFoldClass | [1–3](proved-regExpFoldClass-1.md) | 3 | 6 |
| regExpFoldEdge | [1–1](proved-regExpFoldEdge-1.md) | 1 | 2 |
| regExpFoldIntervals | [1–1](proved-regExpFoldIntervals-1.md) | 1 | 2 |
| regExpFoldMatrix | [1–1](proved-regExpFoldMatrix-1.md) | 1 | 2 |
| regExpForcedIndex | [1–1](proved-regExpForcedIndex-1.md) | 1 | 2 |
| regExpForeignStatic | [1–2](proved-regExpForeignStatic-1.md) | 2 | 4 |
| regExpFrozen | [1–1](proved-regExpFrozen-1.md) | 1 | 2 |
| regExpFunction | [1–2](proved-regExpFunction-1.md) | 2 | 4 |
| regExpGlobal | [1–1](proved-regExpGlobal-1.md) | 1 | 2 |
| regExpGlobalPrint | [1–1](proved-regExpGlobalPrint-1.md) | 1 | 2 |
| regExpGlobalUpdate | [1–1](proved-regExpGlobalUpdate-1.md) | 1 | 2 |
| regExpGrid | [1–1](proved-regExpGrid-1.md) | 1 | 2 |
| regExpGroupArgument | [1–1](proved-regExpGroupArgument-1.md) | 1 | 2 |
| regExpGroupOrder | [1–2](proved-regExpGroupOrder-1.md) | 2 | 4 |
| regExpGroupView | [1–2](proved-regExpGroupView-1.md) | 2 | 4 |
| regExpGroups | [1–1](proved-regExpGroups-1.md) | 1 | 2 |
| regExpGuard | [1–14](proved-regExpGuard-1.md) | 14 | 28 |
| regExpGuarded | [1–1](proved-regExpGuarded-1.md) | 1 | 2 |
| regExpHierarchy | [1–8](proved-regExpHierarchy-1.md) | 8 | 16 |
| regExpHint | [1–1](proved-regExpHint-1.md) | 1 | 2 |
| regExpIdentifierError | [1–2](proved-regExpIdentifierError-1.md) | 2 | 4 |
| regExpIdentity | [1–10](proved-regExpIdentity-1.md) | 10 | 20 |
| regExpIndexCounter | [1–1](proved-regExpIndexCounter-1.md) | 1 | 2 |
| regExpIndexView | [1–4](proved-regExpIndexView-1.md) | 4 | 8 |
| regExpInstanceStorage | [1–1](proved-regExpInstanceStorage-1.md) | 1 | 2 |
| regExpInvalid | [1–65](proved-regExpInvalid-1.md) | 65 | 130 |
| regExpInvalidControl | [1–2](proved-regExpInvalidControl-1.md) | 2 | 4 |
| regExpInventory | [1–1](proved-regExpInventory-1.md) | 1 | 2 |
| regExpInvocation | [1–2](proved-regExpInvocation-1.md) | 2 | 4 |
| regExpItems | [1–7](proved-regExpItems-1.md) | 7 | 14 |
| regExpKind | [1–8](proved-regExpKind-1.md) | 8 | 16 |
| regExpLastIndex | [1–1](proved-regExpLastIndex-1.md) | 1 | 2 |
| regExpLegacyArray | [1–1](proved-regExpLegacyArray-1.md) | 1 | 2 |
| regExpLegacyBehind | [1–1](proved-regExpLegacyBehind-1.md) | 1 | 2 |
| regExpLegacyDescriptor | [1–1](proved-regExpLegacyDescriptor-1.md) | 1 | 2 |
| regExpLegacyMatch | [1–6](proved-regExpLegacyMatch-1.md) | 6 | 12 |
| regExpLegacyNames | [1–1](proved-regExpLegacyNames-1.md) | 1 | 2 |
| regExpLegacyParts | [1–4](proved-regExpLegacyParts-1.md) | 4 | 8 |
| regExpLegacyReuse | [1–1](proved-regExpLegacyReuse-1.md) | 1 | 2 |
| regExpLexicalMatch | [1–1](proved-regExpLexicalMatch-1.md) | 1 | 2 |
| regExpLine | [1–17](proved-regExpLine-1.md) | 17 | 34 |
| regExpLineTable | [1–1](proved-regExpLineTable-1.md) | 1 | 2 |
| regExpLink | [1–2](proved-regExpLink-1.md) | 2 | 4 |
| regExpLiteral | [1–21](proved-regExpLiteral-1.md) | 21 | 42 |
| regExpLiveCursor | [1–2](proved-regExpLiveCursor-1.md) | 2 | 4 |
| regExpLocked | [1–3](proved-regExpLocked-1.md) | 3 | 6 |
| regExpMatchDepth | [1–2](proved-regExpMatchDepth-1.md) | 2 | 4 |
| regExpMatchError | [1–9](proved-regExpMatchError-1.md) | 9 | 18 |
| regExpMatchEvents | [1–1](proved-regExpMatchEvents-1.md) | 1 | 2 |
| regExpMatchIterator | [1–5](proved-regExpMatchIterator-1.md) | 5 | 10 |
| regExpMatchOrder | [1–1](proved-regExpMatchOrder-1.md) | 1 | 2 |
| regExpMatchPoison | [1–2](proved-regExpMatchPoison-1.md) | 2 | 4 |
| regExpMatchReject | [1–3](proved-regExpMatchReject-1.md) | 3 | 6 |
| regExpMatchSlots | [1–2](proved-regExpMatchSlots-1.md) | 2 | 4 |
| regExpMatchSnapshot | [1–2](proved-regExpMatchSnapshot-1.md) | 2 | 4 |
| regExpMatches | [1–6](proved-regExpMatches-1.md) | 6 | 12 |
| regExpMeasured | [1–2](proved-regExpMeasured-1.md) | 2 | 4 |
| regExpModeError | [1–77](proved-regExpModeError-1.md) | 77 | 154 |
| regExpModifier | [1–52](proved-regExpModifier-1.md) | 52 | 104 |
| regExpModifierParts | [1–1](proved-regExpModifierParts-1.md) | 1 | 2 |
| regExpNameAccess | [1–2](proved-regExpNameAccess-1.md) | 2 | 4 |
| regExpNameBehind | [1–1](proved-regExpNameBehind-1.md) | 1 | 2 |
| regExpNameEval | [1–1](proved-regExpNameEval-1.md) | 1 | 2 |
| regExpNameMatch | [1–2](proved-regExpNameMatch-1.md) | 2 | 4 |
| regExpNameReplace | [1–1](proved-regExpNameReplace-1.md) | 1 | 2 |
| regExpNamed | [1–15](proved-regExpNamed-1.md) | 15 | 30 |
| regExpNamedIterator | [1–1](proved-regExpNamedIterator-1.md) | 1 | 2 |
| regExpNamedSeparator | [1–1](proved-regExpNamedSeparator-1.md) | 1 | 2 |
| regExpNegativeIndex | [1–1](proved-regExpNegativeIndex-1.md) | 1 | 2 |
| regExpNest | [1–2](proved-regExpNest-1.md) | 2 | 4 |
| regExpNewMatcher | [1–2](proved-regExpNewMatcher-1.md) | 2 | 4 |
| regExpNewTarget | [1–1](proved-regExpNewTarget-1.md) | 1 | 2 |
| regExpNumberSplit | [1–2](proved-regExpNumberSplit-1.md) | 2 | 4 |
| regExpOffset | [1–3](proved-regExpOffset-1.md) | 3 | 6 |
| regExpOutput | [1–2](proved-regExpOutput-1.md) | 2 | 4 |
| regExpOverride | [1–3](proved-regExpOverride-1.md) | 3 | 6 |
| regExpOwnGroups | [1–2](proved-regExpOwnGroups-1.md) | 2 | 4 |
| regExpPairKeys | [1–4](proved-regExpPairKeys-1.md) | 4 | 8 |
| regExpParts | [1–11](proved-regExpParts-1.md) | 11 | 22 |
| regExpPassage | [1–3](proved-regExpPassage-1.md) | 3 | 6 |
| regExpPastEnd | [1–1](proved-regExpPastEnd-1.md) | 1 | 2 |
| regExpPatternReplace | [1–1](proved-regExpPatternReplace-1.md) | 1 | 2 |
| regExpPoint | [1–3](proved-regExpPoint-1.md) | 3 | 6 |
| regExpPointReference | [1–1](proved-regExpPointReference-1.md) | 1 | 2 |
| regExpProperties | [1–3](proved-regExpProperties-1.md) | 3 | 6 |
| regExpPrototypeForeign | [1–1](proved-regExpPrototypeForeign-1.md) | 1 | 2 |
| regExpPrototypeSurface | [1–1](proved-regExpPrototypeSurface-1.md) | 1 | 2 |
| regExpPunctuation | [1–1](proved-regExpPunctuation-1.md) | 1 | 2 |
| regExpQuery | [1–6](proved-regExpQuery-1.md) | 6 | 12 |
| regExpQuote | [1–4](proved-regExpQuote-1.md) | 4 | 8 |
| regExpQuoteUnicode | [1–1](proved-regExpQuoteUnicode-1.md) | 1 | 2 |
| regExpRangeEval | [1–1](proved-regExpRangeEval-1.md) | 1 | 2 |
| regExpRawUnits | [1–2](proved-regExpRawUnits-1.md) | 2 | 4 |
| regExpReceiver | [1–4](proved-regExpReceiver-1.md) | 4 | 8 |
| regExpRecompile | [1–7](proved-regExpRecompile-1.md) | 7 | 14 |
| regExpReferences | [1–4](proved-regExpReferences-1.md) | 4 | 8 |
| regExpRelation | [1–4](proved-regExpRelation-1.md) | 4 | 8 |
| regExpReparse | [1–1](proved-regExpReparse-1.md) | 1 | 2 |
| regExpReplaceCompile | [1–1](proved-regExpReplaceCompile-1.md) | 1 | 2 |
| regExpReplaceCounter | [1–1](proved-regExpReplaceCounter-1.md) | 1 | 2 |
| regExpReplaceGetter | [1–1](proved-regExpReplaceGetter-1.md) | 1 | 2 |
| regExpReplaceState | [1–10](proved-regExpReplaceState-1.md) | 10 | 20 |
| regExpReplaceTrace | [1–1](proved-regExpReplaceTrace-1.md) | 1 | 2 |
| regExpResult | [1–17](proved-regExpResult-1.md) | 17 | 34 |
| regExpResultProbe | [1–2](proved-regExpResultProbe-1.md) | 2 | 4 |
| regExpSearchTrace | [1–1](proved-regExpSearchTrace-1.md) | 1 | 2 |
| regExpSeparatorObject | [1–1](proved-regExpSeparatorObject-1.md) | 1 | 2 |
| regExpSequence | [1–1](proved-regExpSequence-1.md) | 1 | 2 |
| regExpSeries | [1–4](proved-regExpSeries-1.md) | 4 | 8 |
| regExpSetAlias | [1–3](proved-regExpSetAlias-1.md) | 3 | 6 |
| regExpShadow | [1–3](proved-regExpShadow-1.md) | 3 | 6 |
| regExpShadowDescriptor | [1–1](proved-regExpShadowDescriptor-1.md) | 1 | 2 |
| regExpShield | [1–1](proved-regExpShield-1.md) | 1 | 2 |
| regExpSource | [1–3](proved-regExpSource-1.md) | 3 | 6 |
| regExpSpace | [1–2](proved-regExpSpace-1.md) | 2 | 4 |
| regExpSpaceLoop | [1–1](proved-regExpSpaceLoop-1.md) | 1 | 2 |
| regExpSpaceProbe | [1–1](proved-regExpSpaceProbe-1.md) | 1 | 2 |
| regExpSplitBorrowed | [1–1](proved-regExpSplitBorrowed-1.md) | 1 | 2 |
| regExpSplitCapture | [1–3](proved-regExpSplitCapture-1.md) | 3 | 6 |
| regExpSplitClamp | [1–1](proved-regExpSplitClamp-1.md) | 1 | 2 |
| regExpSplitDeleted | [1–1](proved-regExpSplitDeleted-1.md) | 1 | 2 |
| regExpSplitDynamic | [1–13](proved-regExpSplitDynamic-1.md) | 13 | 26 |
| regExpSplitEarly | [1–4](proved-regExpSplitEarly-1.md) | 4 | 8 |
| regExpSplitForeign | [1–1](proved-regExpSplitForeign-1.md) | 1 | 2 |
| regExpSplitInherited | [1–1](proved-regExpSplitInherited-1.md) | 1 | 2 |
| regExpSplitIsRegExp | [1–1](proved-regExpSplitIsRegExp-1.md) | 1 | 2 |
| regExpSplitOvershoot | [1–1](proved-regExpSplitOvershoot-1.md) | 1 | 2 |
| regExpSplitSpecies | [1–5](proved-regExpSplitSpecies-1.md) | 5 | 10 |
| regExpSplitSwap | [1–1](proved-regExpSplitSwap-1.md) | 1 | 2 |
| regExpSplitTrace | [1–1](proved-regExpSplitTrace-1.md) | 1 | 2 |
| regExpStatement | [1–8](proved-regExpStatement-1.md) | 8 | 16 |
| regExpStatementEval | [1–2](proved-regExpStatementEval-1.md) | 2 | 4 |
| regExpStickyChain | [1–2](proved-regExpStickyChain-1.md) | 2 | 4 |
| regExpStickyTable | [1–1](proved-regExpStickyTable-1.md) | 1 | 2 |
| regExpStrictReset | [1–2](proved-regExpStrictReset-1.md) | 2 | 4 |
| regExpSubclassCallback | [1–1](proved-regExpSubclassCallback-1.md) | 1 | 2 |
| regExpSubclassReplace | [1–1](proved-regExpSubclassReplace-1.md) | 1 | 2 |
| regExpSubstitution | [1–16](proved-regExpSubstitution-1.md) | 16 | 32 |
| regExpSweep | [1–2](proved-regExpSweep-1.md) | 2 | 4 |
| regExpSymbolCall | [1–3](proved-regExpSymbolCall-1.md) | 3 | 6 |
| regExpSymbolSplit | [1–1](proved-regExpSymbolSplit-1.md) | 1 | 2 |
| regExpTemplate | [1–7](proved-regExpTemplate-1.md) | 7 | 14 |
| regExpTestCursor | [1–1](proved-regExpTestCursor-1.md) | 1 | 2 |
| regExpTestTrailing | [1–1](proved-regExpTestTrailing-1.md) | 1 | 2 |
| regExpText | [1–1](proved-regExpText-1.md) | 1 | 2 |
| regExpTextCollect | [1–1](proved-regExpTextCollect-1.md) | 1 | 2 |
| regExpTextMatch | [1–1](proved-regExpTextMatch-1.md) | 1 | 2 |
| regExpTextReplace | [1–1](proved-regExpTextReplace-1.md) | 1 | 2 |
| regExpTextSearch | [1–2](proved-regExpTextSearch-1.md) | 2 | 4 |
| regExpTextSeparator | [1–1](proved-regExpTextSeparator-1.md) | 1 | 2 |
| regExpThisSloppy | [1–1](proved-regExpThisSloppy-1.md) | 1 | 1 |
| regExpThisStrict | [1–1](proved-regExpThisStrict-1.md) | 1 | 1 |
| regExpThrow | [1–5](proved-regExpThrow-1.md) | 5 | 10 |
| regExpTrack | [1–1](proved-regExpTrack-1.md) | 1 | 2 |
| regExpUGrammar | [1–1](proved-regExpUGrammar-1.md) | 1 | 2 |
| regExpUnicodeError | [1–8](proved-regExpUnicodeError-1.md) | 8 | 16 |
| regExpUnicodeExec | [1–3](proved-regExpUnicodeExec-1.md) | 3 | 6 |
| regExpUnicodeFlag | [1–2](proved-regExpUnicodeFlag-1.md) | 2 | 4 |
| regExpUnicodeLoop | [1–3](proved-regExpUnicodeLoop-1.md) | 3 | 6 |
| regExpUnicodeMatch | [1–4](proved-regExpUnicodeMatch-1.md) | 4 | 8 |
| regExpUnicodeRows | [1–4](proved-regExpUnicodeRows-1.md) | 4 | 8 |
| regExpUnicodeSplit | [1–2](proved-regExpUnicodeSplit-1.md) | 2 | 4 |
| regExpUnitEscape | [1–2](proved-regExpUnitEscape-1.md) | 2 | 4 |
| regExpVarTest | [1–1](proved-regExpVarTest-1.md) | 1 | 2 |
| regExpWide | [1–1](proved-regExpWide-1.md) | 1 | 2 |
| regExpWordFallback | [1–1](proved-regExpWordFallback-1.md) | 1 | 2 |
| regExpWordIterator | [1–2](proved-regExpWordIterator-1.md) | 2 | 4 |
| regExpZero | [1–5](proved-regExpZero-1.md) | 5 | 10 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| regexpFlagAccess | [1–30](proved-regexpFlagAccess-1.md) | 30 | 60 |
| regexpFlagDescriptor | [1–11](proved-regexpFlagDescriptor-1.md) | 11 | 22 |
| regexpFlagProperty | [1–22](proved-regexpFlagProperty-1.md) | 22 | 44 |
| regexpFlagRealm | [1–8](proved-regexpFlagRealm-1.md) | 8 | 16 |
| regexpFlagWrite | [1–3](proved-regexpFlagWrite-1.md) | 3 | 6 |
| regexpFlags | [1–13](proved-regexpFlags-1.md) | 13 | 26 |
| relationBrand | [1–9](proved-relationBrand-1.md) | 9 | 18 |
| relationBrandSloppy | [1–1](proved-relationBrandSloppy-1.md) | 1 | 1 |
| relationCode | [1–16](proved-relationCode-1.md) | 16 | 32 |
| relationMethod | [1–9](proved-relationMethod-1.md) | 9 | 18 |
| relationOrder | [1–30](proved-relationOrder-1.md) | 30 | 60 |
| relationOrderSloppy | [1–2](proved-relationOrderSloppy-1.md) | 2 | 2 |
| relationRhs | [1–2](proved-relationRhs-1.md) | 2 | 4 |
| relationalEffects | [1–9](proved-relationalEffects-1.md) | 9 | 18 |
| resolution | [1–33](proved-resolution-1.md) | 33 | 33 |
| resourceBrand | [1–22](proved-resourceBrand-1.md) | 22 | 44 |
| resourceConstruct | [1–10](proved-resourceConstruct-1.md) | 10 | 20 |
| resourceEffect | [1–14](proved-resourceEffect-1.md) | 14 | 28 |
| resourceEffectAsync | [1–18](proved-resourceEffectAsync-1.md) | 18 | 36 |
| resourceEffectMove | [1–1](proved-resourceEffectMove-1.md) | 1 | 2 |
| resourceEffectMoveAsync | [1–1](proved-resourceEffectMoveAsync-1.md) | 1 | 2 |
| resourceEffectOrder | [1–1](proved-resourceEffectOrder-1.md) | 1 | 2 |
| resourceErrors | [1–20](proved-resourceErrors-1.md) | 20 | 40 |
| resourceInspect | [1–14](proved-resourceInspect-1.md) | 14 | 28 |
| resourceIsConstructor | [1–12](proved-resourceIsConstructor-1.md) | 12 | 24 |
| resourceMetadata | [1–39](proved-resourceMetadata-1.md) | 39 | 78 |
| resourceNewTarget | [1–8](proved-resourceNewTarget-1.md) | 8 | 16 |
| resourceReject | [1–2](proved-resourceReject-1.md) | 2 | 4 |
| resourceStack | [1–49](proved-resourceStack-1.md) | 49 | 98 |
| resourceSymbols | [1–2](proved-resourceSymbols-1.md) | 2 | 4 |
| resourceSymbolsProperties | [1–3](proved-resourceSymbolsProperties-1.md) | 3 | 6 |
| resourceSymbolsRealm | [1–3](proved-resourceSymbolsRealm-1.md) | 3 | 6 |
| resourceTargetRealmCase | [1–2](proved-resourceTargetRealmCase-1.md) | 2 | 4 |
| resourceTurn | [1–7](proved-resourceTurn-1.md) | 7 | 14 |
| restArguments | [1–4](proved-restArguments-1.md) | 4 | 8 |
| restCapture | [1–2](proved-restCapture-1.md) | 2 | 4 |
| restSubclass | [1–1](proved-restSubclass-1.md) | 1 | 2 |
| returnFlow | [1–4](proved-returnFlow-1.md) | 4 | 8 |
| runtime | [1–31](proved-runtime-1.md) | 31 | 57 |
| scalarArgument | [1–8](proved-scalarArgument-1.md) | 8 | 16 |
| scalarConstructor | [1–2](proved-scalarConstructor-1.md) | 2 | 4 |
| scalarConstructorProbe | [1–1](proved-scalarConstructorProbe-1.md) | 1 | 2 |
| scalarConstructorStrict | [1–1](proved-scalarConstructorStrict-1.md) | 1 | 1 |
| scopeEval | [1–23](proved-scopeEval-1.md) | 23 | 23 |
| scopes | [1–87](proved-scopes-1.md) | 87 | 142 |
| scriptReceiver | [1–1](proved-scriptReceiver-1.md) | 1 | 2 |
| scriptReceiverDynamic | [1–3](proved-scriptReceiverDynamic-1.md) | 3 | 6 |
| scriptReceiverSloppy | [1–1](proved-scriptReceiverSloppy-1.md) | 1 | 1 |
| searchEffects | [1–149](proved-searchEffects-1.md) | 149 | 298 |
| shadowBase | [1–6](proved-shadowBase-1.md) | 6 | 12 |
| shadowBaseCtor | [1–1](proved-shadowBaseCtor-1.md) | 1 | 2 |
| shadowBaseProperty | [1–11](proved-shadowBaseProperty-1.md) | 11 | 22 |
| shadowCall | [1–8](proved-shadowCall-1.md) | 8 | 16 |
| shadowCatalogue | [1–2](proved-shadowCatalogue-1.md) | 2 | 4 |
| shadowEffects | [1–5](proved-shadowEffects-1.md) | 5 | 10 |
| shadowEval | [1–4](proved-shadowEval-1.md) | 4 | 8 |
| shadowEvalOther | [1–1](proved-shadowEvalOther-1.md) | 1 | 2 |
| shadowGate | [1–4](proved-shadowGate-1.md) | 4 | 8 |
| shadowGateCtor | [1–2](proved-shadowGateCtor-1.md) | 2 | 4 |
| shadowGlobalsAvailable | [1–1](proved-shadowGlobalsAvailable-1.md) | 1 | 2 |
| shadowOrigin | [1–2](proved-shadowOrigin-1.md) | 2 | 4 |
| shadowRoute | [1–3](proved-shadowRoute-1.md) | 3 | 6 |
| shadowSymbol | [1–1](proved-shadowSymbol-1.md) | 1 | 2 |
| shadowWrap | [1–4](proved-shadowWrap-1.md) | 4 | 8 |
| shadowWrapProperty | [1–2](proved-shadowWrapProperty-1.md) | 2 | 4 |
| simpleFormal | [1–7](proved-simpleFormal-1.md) | 7 | 7 |
| simpleFormalEval | [1–1](proved-simpleFormalEval-1.md) | 1 | 1 |
| smArraySubclass | [1–1](proved-smArraySubclass-1.md) | 1 | 2 |
| smArrayTarget | [1–1](proved-smArrayTarget-1.md) | 1 | 2 |
| smAsyncConstruct | [1–1](proved-smAsyncConstruct-1.md) | 1 | 2 |
| smAsyncEscape | [1–1](proved-smAsyncEscape-1.md) | 1 | 2 |
| smAsyncProperty | [1–1](proved-smAsyncProperty-1.md) | 1 | 2 |
| smAsyncString | [1–1](proved-smAsyncString-1.md) | 1 | 2 |
| smAwaitArrow | [1–1](proved-smAwaitArrow-1.md) | 1 | 2 |
| smAwaitParams | [1–1](proved-smAwaitParams-1.md) | 1 | 2 |
| smBreak | [1–1](proved-smBreak-1.md) | 1 | 2 |
| smCapturedGc | [1–1](proved-smCapturedGc-1.md) | 1 | 2 |
| smClassAccessorSyntax | [1–1](proved-smClassAccessorSyntax-1.md) | 1 | 2 |
| smClassArrow | [1–3](proved-smClassArrow-1.md) | 3 | 6 |
| smClassBound | [1–1](proved-smClassBound-1.md) | 1 | 2 |
| smClassBuiltins | [1–1](proved-smClassBuiltins-1.md) | 1 | 2 |
| smClassCatch | [1–2](proved-smClassCatch-1.md) | 2 | 4 |
| smClassConstruct | [1–2](proved-smClassConstruct-1.md) | 2 | 4 |
| smClassDirect | [1–4](proved-smClassDirect-1.md) | 4 | 8 |
| smClassEnvironments | [1–1](proved-smClassEnvironments-1.md) | 1 | 2 |
| smClassEval | [1–4](proved-smClassEval-1.md) | 4 | 8 |
| smClassHeritage | [1–1](proved-smClassHeritage-1.md) | 1 | 2 |
| smClassInstalled | [1–1](proved-smClassInstalled-1.md) | 1 | 2 |
| smClassLabels | [1–1](proved-smClassLabels-1.md) | 1 | 2 |
| smClassLoop | [1–6](proved-smClassLoop-1.md) | 6 | 12 |
| smClassMembers | [1–2](proved-smClassMembers-1.md) | 2 | 4 |
| smClassOverwrite | [1–1](proved-smClassOverwrite-1.md) | 1 | 2 |
| smClassProperty | [1–2](proved-smClassProperty-1.md) | 2 | 4 |
| smClassPrototype | [1–1](proved-smClassPrototype-1.md) | 1 | 2 |
| smClassReject | [1–3](proved-smClassReject-1.md) | 3 | 6 |
| smClassStash | [1–1](proved-smClassStash-1.md) | 1 | 2 |
| smClassStrict | [1–1](proved-smClassStrict-1.md) | 1 | 2 |
| smClassText | [1–1](proved-smClassText-1.md) | 1 | 2 |
| smClose | [1–1](proved-smClose-1.md) | 1 | 2 |
| smCompile | [1–4](proved-smCompile-1.md) | 4 | 8 |
| smDelegate | [1–7](proved-smDelegate-1.md) | 7 | 14 |
| smDispatch | [1–1](proved-smDispatch-1.md) | 1 | 2 |
| smEvalSyntax | [1–3](proved-smEvalSyntax-1.md) | 3 | 6 |
| smFieldBinding | [1–2](proved-smFieldBinding-1.md) | 2 | 4 |
| smFieldBindingEval | [1–2](proved-smFieldBindingEval-1.md) | 2 | 4 |
| smFinally | [1–1](proved-smFinally-1.md) | 1 | 2 |
| smGenerated | [1–2](proved-smGenerated-1.md) | 2 | 4 |
| smGeneratedSloppy | [1–1](proved-smGeneratedSloppy-1.md) | 1 | 1 |
| smGeneratorJob | [1–1](proved-smGeneratorJob-1.md) | 1 | 2 |
| smGeneratorObjects | [1–1](proved-smGeneratorObjects-1.md) | 1 | 2 |
| smGeneratorRows | [1–1](proved-smGeneratorRows-1.md) | 1 | 2 |
| smGeneratorRuntime | [1–1](proved-smGeneratorRuntime-1.md) | 1 | 2 |
| smGeneratorSyntax | [1–1](proved-smGeneratorSyntax-1.md) | 1 | 1 |
| smIterationGc | [1–1](proved-smIterationGc-1.md) | 1 | 1 |
| smMethodLiteral | [1–1](proved-smMethodLiteral-1.md) | 1 | 2 |
| smMethodYield | [1–1](proved-smMethodYield-1.md) | 1 | 2 |
| smNonObject | [1–2](proved-smNonObject-1.md) | 2 | 4 |
| smPoison | [1–1](proved-smPoison-1.md) | 1 | 2 |
| smPromiseGetV | [1–1](proved-smPromiseGetV-1.md) | 1 | 1 |
| smPromiseMeta | [1–2](proved-smPromiseMeta-1.md) | 2 | 4 |
| smPromiseReaction | [1–3](proved-smPromiseReaction-1.md) | 3 | 6 |
| smShell | [1–3](proved-smShell-1.md) | 3 | 6 |
| smStrictArray | [1–6](proved-smStrictArray-1.md) | 6 | 12 |
| smStrictBindings | [1–2](proved-smStrictBindings-1.md) | 2 | 4 |
| smStrictBindingsSloppy | [1–1](proved-smStrictBindingsSloppy-1.md) | 1 | 1 |
| smStrictControl | [1–2](proved-smStrictControl-1.md) | 2 | 4 |
| smStrictEval | [1–1](proved-smStrictEval-1.md) | 1 | 2 |
| smStrictFormals | [1–2](proved-smStrictFormals-1.md) | 2 | 4 |
| smStrictFrozen | [1–1](proved-smStrictFrozen-1.md) | 1 | 2 |
| smStrictGet | [1–1](proved-smStrictGet-1.md) | 1 | 2 |
| smStrictGlobal | [1–1](proved-smStrictGlobal-1.md) | 1 | 2 |
| smStrictLast | [1–1](proved-smStrictLast-1.md) | 1 | 2 |
| smStrictLegacy | [1–2](proved-smStrictLegacy-1.md) | 2 | 4 |
| smStrictLength | [1–1](proved-smStrictLength-1.md) | 1 | 2 |
| smStrictMethod | [1–1](proved-smStrictMethod-1.md) | 1 | 2 |
| smStrictOrigin | [1–1](proved-smStrictOrigin-1.md) | 1 | 2 |
| smStrictPrologue | [1–1](proved-smStrictPrologue-1.md) | 1 | 2 |
| smStrictPrologueSloppy | [1–1](proved-smStrictPrologueSloppy-1.md) | 1 | 1 |
| smStrictProperties | [1–1](proved-smStrictProperties-1.md) | 1 | 2 |
| smStrictPut | [1–1](proved-smStrictPut-1.md) | 1 | 2 |
| smStrictPutSloppy | [1–1](proved-smStrictPutSloppy-1.md) | 1 | 1 |
| smStrictRebind | [1–1](proved-smStrictRebind-1.md) | 1 | 2 |
| smStrictReceiver | [1–1](proved-smStrictReceiver-1.md) | 1 | 2 |
| smStrictReceiverSloppy | [1–3](proved-smStrictReceiverSloppy-1.md) | 3 | 3 |
| smStrictShrink | [1–1](proved-smStrictShrink-1.md) | 1 | 1 |
| smStrictSlots | [1–3](proved-smStrictSlots-1.md) | 3 | 6 |
| smStrictStatement | [1–1](proved-smStrictStatement-1.md) | 1 | 2 |
| smStrictSyntax | [1–9](proved-smStrictSyntax-1.md) | 9 | 18 |
| smStrictWrites | [1–4](proved-smStrictWrites-1.md) | 4 | 8 |
| smSuperAbsent | [1–3](proved-smSuperAbsent-1.md) | 3 | 6 |
| smSuperAccess | [1–3](proved-smSuperAccess-1.md) | 3 | 6 |
| smSuperBypass | [1–3](proved-smSuperBypass-1.md) | 3 | 6 |
| smSuperDelete | [1–2](proved-smSuperDelete-1.md) | 2 | 4 |
| smSuperDepth | [1–1](proved-smSuperDepth-1.md) | 1 | 2 |
| smSuperDispatch | [1–3](proved-smSuperDispatch-1.md) | 3 | 6 |
| smSuperEval | [1–2](proved-smSuperEval-1.md) | 2 | 4 |
| smSuperHome | [1–1](proved-smSuperHome-1.md) | 1 | 2 |
| smSuperIteration | [1–1](proved-smSuperIteration-1.md) | 1 | 2 |
| smSuperOnce | [1–1](proved-smSuperOnce-1.md) | 1 | 2 |
| smSuperPattern | [1–1](proved-smSuperPattern-1.md) | 1 | 2 |
| smSuperPrimitive | [1–1](proved-smSuperPrimitive-1.md) | 1 | 2 |
| smSuperProxy | [1–1](proved-smSuperProxy-1.md) | 1 | 2 |
| smSuperProxyChain | [1–1](proved-smSuperProxyChain-1.md) | 1 | 2 |
| smSuperRefusal | [1–1](proved-smSuperRefusal-1.md) | 1 | 2 |
| smSuperRefusalSloppy | [1–1](proved-smSuperRefusalSloppy-1.md) | 1 | 1 |
| smSuperRoute | [1–1](proved-smSuperRoute-1.md) | 1 | 2 |
| smSuperSelect | [1–2](proved-smSuperSelect-1.md) | 2 | 4 |
| smSuperSpread | [1–2](proved-smSuperSpread-1.md) | 2 | 4 |
| smSuperSyntax | [1–1](proved-smSuperSyntax-1.md) | 1 | 2 |
| smSuperUpdate | [1–1](proved-smSuperUpdate-1.md) | 1 | 2 |
| smTargetArgs | [1–1](proved-smTargetArgs-1.md) | 1 | 2 |
| smTargetCall | [1–1](proved-smTargetCall-1.md) | 1 | 2 |
| smTargetCallDynamic | [1–1](proved-smTargetCallDynamic-1.md) | 1 | 2 |
| smTargetDefaults | [1–1](proved-smTargetDefaults-1.md) | 1 | 2 |
| smTargetLexical | [1–3](proved-smTargetLexical-1.md) | 3 | 6 |
| smTargetMethods | [1–1](proved-smTargetMethods-1.md) | 1 | 2 |
| smTargetRealm | [1–1](proved-smTargetRealm-1.md) | 1 | 2 |
| smTypedAccessor | [1–1](proved-smTypedAccessor-1.md) | 1 | 2 |
| smTypedAccessorRealm | [1–1](proved-smTypedAccessorRealm-1.md) | 1 | 2 |
| smTypedAcross | [1–1](proved-smTypedAcross-1.md) | 1 | 2 |
| smTypedBridge | [1–1](proved-smTypedBridge-1.md) | 1 | 2 |
| smTypedBuffer | [1–2](proved-smTypedBuffer-1.md) | 2 | 4 |
| smTypedClone | [1–1](proved-smTypedClone-1.md) | 1 | 2 |
| smTypedCoerce | [1–1](proved-smTypedCoerce-1.md) | 1 | 2 |
| smTypedCompare | [1–1](proved-smTypedCompare-1.md) | 1 | 2 |
| smTypedDetach | [1–3](proved-smTypedDetach-1.md) | 3 | 6 |
| smTypedEmpty | [1–1](proved-smTypedEmpty-1.md) | 1 | 2 |
| smTypedEnd | [1–1](proved-smTypedEnd-1.md) | 1 | 2 |
| smTypedEntry | [1–2](proved-smTypedEntry-1.md) | 2 | 4 |
| smTypedFill | [1–1](proved-smTypedFill-1.md) | 1 | 2 |
| smTypedFind | [1–2](proved-smTypedFind-1.md) | 2 | 4 |
| smTypedForeign | [1–1](proved-smTypedForeign-1.md) | 1 | 2 |
| smTypedIncludes | [1–1](proved-smTypedIncludes-1.md) | 1 | 2 |
| smTypedLocate | [1–1](proved-smTypedLocate-1.md) | 1 | 2 |
| smTypedOffset | [1–1](proved-smTypedOffset-1.md) | 1 | 2 |
| smTypedOwn | [1–1](proved-smTypedOwn-1.md) | 1 | 2 |
| smTypedPoison | [1–2](proved-smTypedPoison-1.md) | 2 | 4 |
| smTypedPoisonBuffer | [1–1](proved-smTypedPoisonBuffer-1.md) | 1 | 2 |
| smTypedRelative | [1–1](proved-smTypedRelative-1.md) | 1 | 2 |
| smTypedReplace | [1–1](proved-smTypedReplace-1.md) | 1 | 2 |
| smTypedReverse | [1–1](proved-smTypedReverse-1.md) | 1 | 2 |
| smTypedSearch | [1–2](proved-smTypedSearch-1.md) | 2 | 4 |
| smTypedSet | [1–1](proved-smTypedSet-1.md) | 1 | 2 |
| smTypedSetDetach | [1–1](proved-smTypedSetDetach-1.md) | 1 | 2 |
| smTypedShadow | [1–1](proved-smTypedShadow-1.md) | 1 | 2 |
| smTypedShell | [1–2](proved-smTypedShell-1.md) | 2 | 4 |
| smTypedSorted | [1–1](proved-smTypedSorted-1.md) | 1 | 2 |
| smTypedSpecies | [1–1](proved-smTypedSpecies-1.md) | 1 | 2 |
| smTypedTies | [1–1](proved-smTypedTies-1.md) | 1 | 2 |
| smTypedWalk | [1–3](proved-smTypedWalk-1.md) | 3 | 6 |
| smTypedWrap | [1–1](proved-smTypedWrap-1.md) | 1 | 2 |
| smYieldIdentifier | [1–1](proved-smYieldIdentifier-1.md) | 1 | 1 |
| speciesIdentity | [1–3](proved-speciesIdentity-1.md) | 3 | 6 |
| speciesMeta | [1–2](proved-speciesMeta-1.md) | 2 | 4 |
| spread | [1–72](proved-spread-1.md) | 72 | 144 |
| statementPair | [1–32](proved-statementPair-1.md) | 32 | 64 |
| statementPairEval | [1–32](proved-statementPairEval-1.md) | 32 | 64 |
| statementTrail | [1–2](proved-statementTrail-1.md) | 2 | 4 |
| statementTrailSloppy | [1–1](proved-statementTrailSloppy-1.md) | 1 | 1 |
| staticArrow | [1–8](proved-staticArrow-1.md) | 8 | 16 |
| staticArrowUsing | [1–1](proved-staticArrowUsing-1.md) | 1 | 2 |
| strictCaller | [1–19](proved-strictCaller-1.md) | 19 | 19 |
| strictCallerEval | [1–4](proved-strictCallerEval-1.md) | 4 | 4 |
| stringAbrupt | [1–12](proved-stringAbrupt-1.md) | 12 | 24 |
| stringAdvanceIndex | [1–1](proved-stringAdvanceIndex-1.md) | 1 | 2 |
| stringAnnexConstructor | [1–1](proved-stringAnnexConstructor-1.md) | 1 | 2 |
| stringAnnexProperties | [1–3](proved-stringAnnexProperties-1.md) | 3 | 6 |
| stringAnnexSubstr | [1–10](proved-stringAnnexSubstr-1.md) | 10 | 20 |
| stringArrayIndex | [1–2](proved-stringArrayIndex-1.md) | 2 | 4 |
| stringAtPrimitive | [1–1](proved-stringAtPrimitive-1.md) | 1 | 2 |
| stringBorrowed | [1–3](proved-stringBorrowed-1.md) | 3 | 6 |
| stringBoundMatch | [1–1](proved-stringBoundMatch-1.md) | 1 | 2 |
| stringBoundSplit | [1–1](proved-stringBoundSplit-1.md) | 1 | 2 |
| stringBraced | [1–1](proved-stringBraced-1.md) | 1 | 2 |
| stringBuild | [1–28](proved-stringBuild-1.md) | 28 | 56 |
| stringCallable | [1–1](proved-stringCallable-1.md) | 1 | 2 |
| stringCallback | [1–3](proved-stringCallback-1.md) | 3 | 6 |
| stringCallbackLog | [1–2](proved-stringCallbackLog-1.md) | 2 | 4 |
| stringCalls | [1–91](proved-stringCalls-1.md) | 91 | 182 |
| stringCase | [1–6](proved-stringCase-1.md) | 6 | 12 |
| stringCaseChecks | [1–4](proved-stringCaseChecks-1.md) | 4 | 8 |
| stringCaseEval | [1–2](proved-stringCaseEval-1.md) | 2 | 4 |
| stringCaseFallback | [1–4](proved-stringCaseFallback-1.md) | 4 | 8 |
| stringCaseLegacy | [1–16](proved-stringCaseLegacy-1.md) | 16 | 32 |
| stringCasePlane | [1–1](proved-stringCasePlane-1.md) | 1 | 2 |
| stringCasePoint | [1–1](proved-stringCasePoint-1.md) | 1 | 2 |
| stringCaseProjection | [1–2](proved-stringCaseProjection-1.md) | 2 | 4 |
| stringCast | [1–6](proved-stringCast-1.md) | 6 | 12 |
| stringCharLoop | [1–3](proved-stringCharLoop-1.md) | 3 | 6 |
| stringCodeAlias | [1–3](proved-stringCodeAlias-1.md) | 3 | 6 |
| stringCodeGetter | [1–1](proved-stringCodeGetter-1.md) | 1 | 2 |
| stringCodeHooks | [1–1](proved-stringCodeHooks-1.md) | 1 | 2 |
| stringCodeUnits | [1–6](proved-stringCodeUnits-1.md) | 6 | 12 |
| stringCodeZero | [1–1](proved-stringCodeZero-1.md) | 1 | 2 |
| stringCodes | [1–10](proved-stringCodes-1.md) | 10 | 20 |
| stringConcat | [1–11](proved-stringConcat-1.md) | 11 | 22 |
| stringConcatEffect | [1–2](proved-stringConcatEffect-1.md) | 2 | 4 |
| stringContextReplace | [1–1](proved-stringContextReplace-1.md) | 1 | 2 |
| stringCreation | [1–17](proved-stringCreation-1.md) | 17 | 34 |
| stringCustom | [1–4](proved-stringCustom-1.md) | 4 | 8 |
| stringDefaultHint | [1–1](proved-stringDefaultHint-1.md) | 1 | 2 |
| stringEntrance | [1–9](proved-stringEntrance-1.md) | 9 | 18 |
| stringEvalCall | [1–3](proved-stringEvalCall-1.md) | 3 | 6 |
| stringEvalVar | [1–1](proved-stringEvalVar-1.md) | 1 | 2 |
| stringExotic | [1–12](proved-stringExotic-1.md) | 12 | 24 |
| stringExoticPower | [1–2](proved-stringExoticPower-1.md) | 2 | 4 |
| stringExoticProperties | [1–1](proved-stringExoticProperties-1.md) | 1 | 2 |
| stringExpression | [1–12](proved-stringExpression-1.md) | 12 | 24 |
| stringFactory | [1–6](proved-stringFactory-1.md) | 6 | 12 |
| stringFlags | [1–4](proved-stringFlags-1.md) | 4 | 8 |
| stringForm | [1–129](proved-stringForm-1.md) | 129 | 258 |
| stringFrameCalls | [1–1](proved-stringFrameCalls-1.md) | 1 | 2 |
| stringFunctionSpan | [1–2](proved-stringFunctionSpan-1.md) | 2 | 4 |
| stringGate | [1–4](proved-stringGate-1.md) | 4 | 8 |
| stringGetMethod | [1–2](proved-stringGetMethod-1.md) | 2 | 4 |
| stringGetMethodCompare | [1–1](proved-stringGetMethodCompare-1.md) | 1 | 2 |
| stringGetMethodDeep | [1–1](proved-stringGetMethodDeep-1.md) | 1 | 2 |
| stringGetter | [1–12](proved-stringGetter-1.md) | 12 | 24 |
| stringGlobal | [1–1](proved-stringGlobal-1.md) | 1 | 2 |
| stringGuard | [1–15](proved-stringGuard-1.md) | 15 | 30 |
| stringHint | [1–4](proved-stringHint-1.md) | 4 | 8 |
| stringHook | [1–9](proved-stringHook-1.md) | 9 | 18 |
| stringIndexHooks | [1–2](proved-stringIndexHooks-1.md) | 2 | 4 |
| stringIndexLoop | [1–6](proved-stringIndexLoop-1.md) | 6 | 12 |
| stringIntrinsic | [1–1](proved-stringIntrinsic-1.md) | 1 | 2 |
| stringIntrinsicCall | [1–1](proved-stringIntrinsicCall-1.md) | 1 | 2 |
| stringIteration | [1–2](proved-stringIteration-1.md) | 2 | 4 |
| stringIterationError | [1–1](proved-stringIterationError-1.md) | 1 | 2 |
| stringIteratorForeign | [1–1](proved-stringIteratorForeign-1.md) | 1 | 2 |
| stringLegacySloppy | [1–3](proved-stringLegacySloppy-1.md) | 3 | 3 |
| stringLineEval | [1–5](proved-stringLineEval-1.md) | 5 | 10 |
| stringLocaleEquivalence | [1–2](proved-stringLocaleEquivalence-1.md) | 2 | 4 |
| stringLocaleEval | [1–2](proved-stringLocaleEval-1.md) | 2 | 4 |
| stringLocaleFallback | [1–4](proved-stringLocaleFallback-1.md) | 4 | 8 |
| stringLocaleFields | [1–6](proved-stringLocaleFields-1.md) | 6 | 12 |
| stringLocaleLegacy | [1–16](proved-stringLocaleLegacy-1.md) | 16 | 32 |
| stringLocaleUnicode | [1–6](proved-stringLocaleUnicode-1.md) | 6 | 12 |
| stringLocaleUnits | [1–2](proved-stringLocaleUnits-1.md) | 2 | 4 |
| stringLookahead | [1–1](proved-stringLookahead-1.md) | 1 | 2 |
| stringMatchCreation | [1–2](proved-stringMatchCreation-1.md) | 2 | 4 |
| stringMatchGroups | [1–2](proved-stringMatchGroups-1.md) | 2 | 4 |
| stringMatchIterator | [1–2](proved-stringMatchIterator-1.md) | 2 | 4 |
| stringMatcher | [1–3](proved-stringMatcher-1.md) | 3 | 6 |
| stringMethod | [1–6](proved-stringMethod-1.md) | 6 | 12 |
| stringMethodArity | [1–1](proved-stringMethodArity-1.md) | 1 | 2 |
| stringMethodProbe | [1–1](proved-stringMethodProbe-1.md) | 1 | 2 |
| stringMethodRealm | [1–2](proved-stringMethodRealm-1.md) | 2 | 4 |
| stringMutation | [1–7](proved-stringMutation-1.md) | 7 | 14 |
| stringNestedSpan | [1–2](proved-stringNestedSpan-1.md) | 2 | 4 |
| stringNonCallable | [1–1](proved-stringNonCallable-1.md) | 1 | 2 |
| stringNormalArgument | [1–1](proved-stringNormalArgument-1.md) | 1 | 2 |
| stringNormalMethod | [1–3](proved-stringNormalMethod-1.md) | 3 | 6 |
| stringNormalize | [1–3](proved-stringNormalize-1.md) | 3 | 6 |
| stringNullMatch | [1–2](proved-stringNullMatch-1.md) | 2 | 4 |
| stringNullReplace | [1–2](proved-stringNullReplace-1.md) | 2 | 4 |
| stringNullSplit | [1–1](proved-stringNullSplit-1.md) | 1 | 2 |
| stringNumberSplitPower | [1–2](proved-stringNumberSplitPower-1.md) | 2 | 4 |
| stringObserver | [1–2](proved-stringObserver-1.md) | 2 | 4 |
| stringOverride | [1–3](proved-stringOverride-1.md) | 3 | 6 |
| stringOwnMethod | [1–2](proved-stringOwnMethod-1.md) | 2 | 4 |
| stringPaddingLoop | [1–1](proved-stringPaddingLoop-1.md) | 1 | 2 |
| stringPair | [1–8](proved-stringPair-1.md) | 8 | 16 |
| stringPatternBorrow | [1–7](proved-stringPatternBorrow-1.md) | 7 | 14 |
| stringPatternCallback | [1–4](proved-stringPatternCallback-1.md) | 4 | 8 |
| stringPatternCursor | [1–9](proved-stringPatternCursor-1.md) | 9 | 18 |
| stringPatternDirect | [1–6](proved-stringPatternDirect-1.md) | 6 | 12 |
| stringPatternMatch | [1–7](proved-stringPatternMatch-1.md) | 7 | 14 |
| stringPatternObject | [1–10](proved-stringPatternObject-1.md) | 10 | 20 |
| stringPatternOrder | [1–4](proved-stringPatternOrder-1.md) | 4 | 8 |
| stringPatternPair | [1–5](proved-stringPatternPair-1.md) | 5 | 10 |
| stringPatternSearch | [1–11](proved-stringPatternSearch-1.md) | 11 | 22 |
| stringPatternTemplate | [1–14](proved-stringPatternTemplate-1.md) | 14 | 28 |
| stringPointApply | [1–1](proved-stringPointApply-1.md) | 1 | 2 |
| stringPointBulk | [1–1](proved-stringPointBulk-1.md) | 1 | 2 |
| stringPoison | [1–7](proved-stringPoison-1.md) | 7 | 14 |
| stringPosition | [1–33](proved-stringPosition-1.md) | 33 | 66 |
| stringPrimitiveCall | [1–3](proved-stringPrimitiveCall-1.md) | 3 | 6 |
| stringPrimitiveGuard | [1–2](proved-stringPrimitiveGuard-1.md) | 2 | 4 |
| stringProtocolOverride | [1–4](proved-stringProtocolOverride-1.md) | 4 | 8 |
| stringProtocolUnrelated | [1–1](proved-stringProtocolUnrelated-1.md) | 1 | 2 |
| stringRaw | [1–19](proved-stringRaw-1.md) | 19 | 38 |
| stringRawAssign | [1–1](proved-stringRawAssign-1.md) | 1 | 2 |
| stringRawGetter | [1–3](proved-stringRawGetter-1.md) | 3 | 6 |
| stringRawTag | [1–4](proved-stringRawTag-1.md) | 4 | 8 |
| stringRegExp | [1–6](proved-stringRegExp-1.md) | 6 | 12 |
| stringRepeatLoop | [1–1](proved-stringRepeatLoop-1.md) | 1 | 2 |
| stringReplace | [1–8](proved-stringReplace-1.md) | 8 | 16 |
| stringReplaceCoerce | [1–2](proved-stringReplaceCoerce-1.md) | 2 | 4 |
| stringReplaceConstruct | [1–2](proved-stringReplaceConstruct-1.md) | 2 | 4 |
| stringReplaceGlobal | [1–2](proved-stringReplaceGlobal-1.md) | 2 | 4 |
| stringReplaceMatrix | [1–1](proved-stringReplaceMatrix-1.md) | 1 | 2 |
| stringReplacePlain | [1–4](proved-stringReplacePlain-1.md) | 4 | 8 |
| stringReplaceStatics | [1–1](proved-stringReplaceStatics-1.md) | 1 | 2 |
| stringReplaceThis | [1–2](proved-stringReplaceThis-1.md) | 2 | 2 |
| stringReplacer | [1–2](proved-stringReplacer-1.md) | 2 | 4 |
| stringRoundMV | [1–4](proved-stringRoundMV-1.md) | 4 | 8 |
| stringSearch | [1–67](proved-stringSearch-1.md) | 67 | 134 |
| stringSearchUnits | [1–1](proved-stringSearchUnits-1.md) | 1 | 2 |
| stringSpaceTrim | [1–1](proved-stringSpaceTrim-1.md) | 1 | 2 |
| stringSpanCalls | [1–2](proved-stringSpanCalls-1.md) | 2 | 4 |
| stringSplit | [1–74](proved-stringSplit-1.md) | 74 | 148 |
| stringSplitConstruct | [1–1](proved-stringSplitConstruct-1.md) | 1 | 2 |
| stringSplitEval | [1–1](proved-stringSplitEval-1.md) | 1 | 2 |
| stringSplitFault | [1–3](proved-stringSplitFault-1.md) | 3 | 6 |
| stringSplitInputs | [1–1](proved-stringSplitInputs-1.md) | 1 | 2 |
| stringSplitLog | [1–1](proved-stringSplitLog-1.md) | 1 | 2 |
| stringSplitOrder | [1–6](proved-stringSplitOrder-1.md) | 6 | 12 |
| stringSplitPower | [1–2](proved-stringSplitPower-1.md) | 2 | 4 |
| stringSplitProbe | [1–9](proved-stringSplitProbe-1.md) | 9 | 18 |
| stringSplitSequence | [1–1](proved-stringSplitSequence-1.md) | 1 | 2 |
| stringSplitTagged | [1–2](proved-stringSplitTagged-1.md) | 2 | 4 |
| stringSubstrReference | [1–1](proved-stringSubstrReference-1.md) | 1 | 2 |
| stringSurface | [1–8](proved-stringSurface-1.md) | 8 | 16 |
| stringSurfaceHelper | [1–5](proved-stringSurfaceHelper-1.md) | 5 | 10 |
| stringThisFailure | [1–1](proved-stringThisFailure-1.md) | 1 | 2 |
| stringTrimBox | [1–3](proved-stringTrimBox-1.md) | 3 | 6 |
| stringTrimCallable | [1–1](proved-stringTrimCallable-1.md) | 1 | 2 |
| stringTrimJoin | [1–1](proved-stringTrimJoin-1.md) | 1 | 2 |
| stringTrimTypes | [1–2](proved-stringTrimTypes-1.md) | 2 | 4 |
| stringUnits | [1–20](proved-stringUnits-1.md) | 20 | 40 |
| stringUnusedFlags | [1–1](proved-stringUnusedFlags-1.md) | 1 | 2 |
| stringVisit | [1–4](proved-stringVisit-1.md) | 4 | 8 |
| stringWith | [1–1](proved-stringWith-1.md) | 1 | 1 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
| superCalls | [1–7](proved-superCalls-1.md) | 7 | 14 |
| superCallsRealm | [1–1](proved-superCallsRealm-1.md) | 1 | 2 |
| superCompare | [1–1](proved-superCompare-1.md) | 1 | 2 |
| superCopy | [1–12](proved-superCopy-1.md) | 12 | 24 |
| superErrors | [1–14](proved-superErrors-1.md) | 14 | 28 |
| superErrorsSloppy | [1–2](proved-superErrorsSloppy-1.md) | 2 | 2 |
| superErrorsStrict | [1–2](proved-superErrorsStrict-1.md) | 2 | 2 |
| superItems | [1–24](proved-superItems-1.md) | 24 | 48 |
| superKey | [1–4](proved-superKey-1.md) | 4 | 8 |
| superMethod | [1–17](proved-superMethod-1.md) | 17 | 34 |
| superPoison | [1–4](proved-superPoison-1.md) | 4 | 8 |
| superProperty | [1–4](proved-superProperty-1.md) | 4 | 8 |
| superUnbound | [1–4](proved-superUnbound-1.md) | 4 | 8 |
| suppression | [1–11](proved-suppression-1.md) | 11 | 22 |
| suppressionConstructor | [1–1](proved-suppressionConstructor-1.md) | 1 | 2 |
| suppressionProperties | [1–6](proved-suppressionProperties-1.md) | 6 | 12 |
| suppressionRealmCase | [1–1](proved-suppressionRealmCase-1.md) | 1 | 2 |
| switchMatch | [1–5](proved-switchMatch-1.md) | 5 | 10 |
| switchScope | [1–5](proved-switchScope-1.md) | 5 | 10 |
| switchScopeEval | [1–2](proved-switchScopeEval-1.md) | 2 | 2 |
| symbolAutoBoxSloppy | [1–1](proved-symbolAutoBoxSloppy-1.md) | 1 | 1 |
| symbolAutoBoxStrict | [1–1](proved-symbolAutoBoxStrict-1.md) | 1 | 1 |
| symbolConversion | [1–1](proved-symbolConversion-1.md) | 1 | 2 |
| symbolDescriptor | [1–4](proved-symbolDescriptor-1.md) | 4 | 8 |
| symbolInstance | [1–2](proved-symbolInstance-1.md) | 2 | 4 |
| symbolMethod | [1–16](proved-symbolMethod-1.md) | 16 | 32 |
| symbolRealm | [1–13](proved-symbolRealm-1.md) | 13 | 26 |
| symbolRegistry | [1–9](proved-symbolRegistry-1.md) | 9 | 18 |
| symbolRegistryRealm | [1–2](proved-symbolRegistryRealm-1.md) | 2 | 4 |
| symbolWriteSloppy | [1–1](proved-symbolWriteSloppy-1.md) | 1 | 1 |
| symbolWriteStrict | [1–1](proved-symbolWriteStrict-1.md) | 1 | 1 |
| syncAdapterPromise | [1–1](proved-syncAdapterPromise-1.md) | 1 | 2 |
| syncEvalParams | [1–40](proved-syncEvalParams-1.md) | 40 | 40 |
| targetLines | [1–1](proved-targetLines-1.md) | 1 | 2 |
| targetSuper | [1–2](proved-targetSuper-1.md) | 2 | 4 |
| templateCache | [1–6](proved-templateCache-1.md) | 6 | 12 |
| templateCacheCompile | [1–4](proved-templateCacheCompile-1.md) | 4 | 8 |
| templateCacheEval | [1–1](proved-templateCacheEval-1.md) | 1 | 2 |
| templateCacheLoop | [1–1](proved-templateCacheLoop-1.md) | 1 | 2 |
| templateCacheRealm | [1–1](proved-templateCacheRealm-1.md) | 1 | 2 |
| templateExpressions | [1–24](proved-templateExpressions-1.md) | 24 | 48 |
| templateFlow | [1–3](proved-templateFlow-1.md) | 3 | 6 |
| templateFrozen | [1–1](proved-templateFrozen-1.md) | 1 | 2 |
| templateFrozenSloppy | [1–1](proved-templateFrozenSloppy-1.md) | 1 | 1 |
| templateFrozenStrict | [1–1](proved-templateFrozenStrict-1.md) | 1 | 1 |
| templateLegacyString | [1–1](proved-templateLegacyString-1.md) | 1 | 1 |
| templateSteps | [1–2](proved-templateSteps-1.md) | 2 | 4 |
| templateTags | [1–3](proved-templateTags-1.md) | 3 | 6 |
| templateTagsSloppy | [1–1](proved-templateTagsSloppy-1.md) | 1 | 1 |
| templateTagsStrict | [1–1](proved-templateTagsStrict-1.md) | 1 | 1 |
| templateValues | [1–17](proved-templateValues-1.md) | 17 | 34 |
| temporalAccessor | [1–87](proved-temporalAccessor-1.md) | 87 | 174 |
| temporalAlias | [1–26](proved-temporalAlias-1.md) | 26 | 52 |
| temporalAligned | [1–8](proved-temporalAligned-1.md) | 8 | 16 |
| temporalAnchorRequired | [1–2](proved-temporalAnchorRequired-1.md) | 2 | 4 |
| temporalBagEvents | [1–14](proved-temporalBagEvents-1.md) | 14 | 28 |
| temporalBinaryDuration | [1–6](proved-temporalBinaryDuration-1.md) | 6 | 12 |
| temporalBoundary | [1–96](proved-temporalBoundary-1.md) | 96 | 192 |
| temporalBrand | [1–201](proved-temporalBrand-1.md) | 201 | 402 |
| temporalBuiltin | [1–129](proved-temporalBuiltin-1.md) | 129 | 258 |
| temporalCalendar | [1–88](proved-temporalCalendar-1.md) | 88 | 176 |
| temporalCalendarChange | [1–3](proved-temporalCalendarChange-1.md) | 3 | 6 |
| temporalCalendarChangeHelper | [1–2](proved-temporalCalendarChangeHelper-1.md) | 2 | 4 |
| temporalCalendarClock | [1–3](proved-temporalCalendarClock-1.md) | 3 | 6 |
| temporalCalendarCoercion | [1–5](proved-temporalCalendarCoercion-1.md) | 5 | 10 |
| temporalCalendarFallback | [1–5](proved-temporalCalendarFallback-1.md) | 5 | 10 |
| temporalCalendarInput | [1–43](proved-temporalCalendarInput-1.md) | 43 | 86 |
| temporalCalendarMismatch | [1–6](proved-temporalCalendarMismatch-1.md) | 6 | 12 |
| temporalCalendarObject | [1–3](proved-temporalCalendarObject-1.md) | 3 | 6 |
| temporalCalendarOrder | [1–4](proved-temporalCalendarOrder-1.md) | 4 | 8 |
| temporalCalendarRender | [1–30](proved-temporalCalendarRender-1.md) | 30 | 60 |
| temporalCalendarSum | [1–2](proved-temporalCalendarSum-1.md) | 2 | 4 |
| temporalCarry | [1–12](proved-temporalCarry-1.md) | 12 | 24 |
| temporalChain | [1–52](proved-temporalChain-1.md) | 52 | 104 |
| temporalCoercion | [1–12](proved-temporalCoercion-1.md) | 12 | 24 |
| temporalComposeEvents | [1–7](proved-temporalComposeEvents-1.md) | 7 | 14 |
| temporalConstructor | [1–123](proved-temporalConstructor-1.md) | 123 | 246 |
| temporalConstructorEvents | [1–1](proved-temporalConstructorEvents-1.md) | 1 | 2 |
| temporalConstructorInfinity | [1–12](proved-temporalConstructorInfinity-1.md) | 12 | 24 |
| temporalCycle | [1–52](proved-temporalCycle-1.md) | 52 | 104 |
| temporalDateInstant | [1–2](proved-temporalDateInstant-1.md) | 2 | 4 |
| temporalDateInstantBrand | [1–2](proved-temporalDateInstantBrand-1.md) | 2 | 4 |
| temporalDateInstantConstructor | [1–1](proved-temporalDateInstantConstructor-1.md) | 1 | 2 |
| temporalDateInstantEdge | [1–1](proved-temporalDateInstantEdge-1.md) | 1 | 2 |
| temporalDateInstantProperty | [1–3](proved-temporalDateInstantProperty-1.md) | 3 | 6 |
| temporalDay | [1–84](proved-temporalDay-1.md) | 84 | 168 |
| temporalDayEdge | [1–7](proved-temporalDayEdge-1.md) | 7 | 14 |
| temporalDefault | [1–18](proved-temporalDefault-1.md) | 18 | 36 |
| temporalDefaultHelper | [1–13](proved-temporalDefaultHelper-1.md) | 13 | 26 |
| temporalDelta | [1–108](proved-temporalDelta-1.md) | 108 | 216 |
| temporalDifferenceEvents | [1–12](proved-temporalDifferenceEvents-1.md) | 12 | 24 |
| temporalDisplay | [1–15](proved-temporalDisplay-1.md) | 15 | 30 |
| temporalDisplayCoercion | [1–5](proved-temporalDisplayCoercion-1.md) | 5 | 10 |
| temporalDisplayEvents | [1–8](proved-temporalDisplayEvents-1.md) | 8 | 16 |
| temporalDisplayHelper | [1–4](proved-temporalDisplayHelper-1.md) | 4 | 8 |
| temporalDisplayPlural | [1–5](proved-temporalDisplayPlural-1.md) | 5 | 10 |
| temporalDisplayRound | [1–10](proved-temporalDisplayRound-1.md) | 10 | 20 |
| temporalDisplayTable | [1–16](proved-temporalDisplayTable-1.md) | 16 | 32 |
| temporalDisplayUnits | [1–5](proved-temporalDisplayUnits-1.md) | 5 | 10 |
| temporalDistance | [1–24](proved-temporalDistance-1.md) | 24 | 48 |
| temporalDurationEvents | [1–2](proved-temporalDurationEvents-1.md) | 2 | 4 |
| temporalDurationExactSum | [1–6](proved-temporalDurationExactSum-1.md) | 6 | 12 |
| temporalDurationExcess | [1–6](proved-temporalDurationExcess-1.md) | 6 | 12 |
| temporalDurationInfinity | [1–27](proved-temporalDurationInfinity-1.md) | 27 | 54 |
| temporalDurationLimit | [1–15](proved-temporalDurationLimit-1.md) | 15 | 30 |
| temporalDurationOperand | [1–4](proved-temporalDurationOperand-1.md) | 4 | 8 |
| temporalDurationOperandHelper | [1–12](proved-temporalDurationOperandHelper-1.md) | 12 | 24 |
| temporalDurationOrder | [1–4](proved-temporalDurationOrder-1.md) | 4 | 8 |
| temporalDurationPeak | [1–4](proved-temporalDurationPeak-1.md) | 4 | 8 |
| temporalDurationReject | [1–60](proved-temporalDurationReject-1.md) | 60 | 120 |
| temporalDurationReuse | [1–3](proved-temporalDurationReuse-1.md) | 3 | 6 |
| temporalDurationRoundedSum | [1–2](proved-temporalDurationRoundedSum-1.md) | 2 | 4 |
| temporalDurationString | [1–10](proved-temporalDurationString-1.md) | 10 | 20 |
| temporalDurationStringHelper | [1–16](proved-temporalDurationStringHelper-1.md) | 16 | 32 |
| temporalDurationTables | [1–4](proved-temporalDurationTables-1.md) | 4 | 8 |
| temporalDurationTablesHelper | [1–8](proved-temporalDurationTablesHelper-1.md) | 8 | 16 |
| temporalEarlyFields | [1–5](proved-temporalEarlyFields-1.md) | 5 | 10 |
| temporalEnd | [1–18](proved-temporalEnd-1.md) | 18 | 36 |
| temporalEpoch | [1–10](proved-temporalEpoch-1.md) | 10 | 20 |
| temporalEpochHelper | [1–16](proved-temporalEpochHelper-1.md) | 16 | 32 |
| temporalEra | [1–22](proved-temporalEra-1.md) | 22 | 44 |
| temporalEraValidation | [1–11](proved-temporalEraValidation-1.md) | 11 | 22 |
| temporalFactoryDefaults | [1–1](proved-temporalFactoryDefaults-1.md) | 1 | 2 |
| temporalFactoryDefaultsHelper | [1–5](proved-temporalFactoryDefaultsHelper-1.md) | 5 | 10 |
| temporalFactoryOption | [1–8](proved-temporalFactoryOption-1.md) | 8 | 16 |
| temporalFast | [1–16](proved-temporalFast-1.md) | 16 | 32 |
| temporalFault | [1–16](proved-temporalFault-1.md) | 16 | 32 |
| temporalFieldCopy | [1–1](proved-temporalFieldCopy-1.md) | 1 | 2 |
| temporalFieldCopyHelper | [1–11](proved-temporalFieldCopyHelper-1.md) | 11 | 22 |
| temporalFieldEvents | [1–12](proved-temporalFieldEvents-1.md) | 12 | 24 |
| temporalFieldOrder | [1–12](proved-temporalFieldOrder-1.md) | 12 | 24 |
| temporalFraction | [1–16](proved-temporalFraction-1.md) | 16 | 32 |
| temporalFractionalDigits | [1–29](proved-temporalFractionalDigits-1.md) | 29 | 58 |
| temporalFrom | [1–32](proved-temporalFrom-1.md) | 32 | 64 |
| temporalFuture | [1–22](proved-temporalFuture-1.md) | 22 | 44 |
| temporalGetter | [1–99](proved-temporalGetter-1.md) | 99 | 198 |
| temporalGregorian | [1–14](proved-temporalGregorian-1.md) | 14 | 28 |
| temporalHalfPoint | [1–8](proved-temporalHalfPoint-1.md) | 8 | 16 |
| temporalISOResolution | [1–2](proved-temporalISOResolution-1.md) | 2 | 4 |
| temporalIncrement | [1–34](proved-temporalIncrement-1.md) | 34 | 68 |
| temporalInfinity | [1–31](proved-temporalInfinity-1.md) | 31 | 62 |
| temporalInlineOptions | [1–6](proved-temporalInlineOptions-1.md) | 6 | 12 |
| temporalInlineOptionsHelper | [1–13](proved-temporalInlineOptionsHelper-1.md) | 13 | 26 |
| temporalInstantBounds | [1–3](proved-temporalInstantBounds-1.md) | 3 | 6 |
| temporalInstantInput | [1–8](proved-temporalInstantInput-1.md) | 8 | 16 |
| temporalInterval | [1–6](proved-temporalInterval-1.md) | 6 | 12 |
| temporalIntlCalendar | [1–11](proved-temporalIntlCalendar-1.md) | 11 | 22 |
| temporalInvalid | [1–278](proved-temporalInvalid-1.md) | 278 | 556 |
| temporalJsonRender | [1–17](proved-temporalJsonRender-1.md) | 17 | 34 |
| temporalLargeShift | [1–6](proved-temporalLargeShift-1.md) | 6 | 12 |
| temporalLeap | [1–16](proved-temporalLeap-1.md) | 16 | 32 |
| temporalLeapHelper | [1–16](proved-temporalLeapHelper-1.md) | 16 | 32 |
| temporalLimits | [1–24](proved-temporalLimits-1.md) | 24 | 48 |
| temporalLocaleFormat | [1–29](proved-temporalLocaleFormat-1.md) | 29 | 58 |
| temporalLunarDelta | [1–16](proved-temporalLunarDelta-1.md) | 16 | 32 |
| temporalLunarPair | [1–8](proved-temporalLunarPair-1.md) | 8 | 16 |
| temporalLunarReverse | [1–2](proved-temporalLunarReverse-1.md) | 2 | 4 |
| temporalLunarUpdate | [1–8](proved-temporalLunarUpdate-1.md) | 8 | 16 |
| temporalMatrixDate | [1–46](proved-temporalMatrixDate-1.md) | 46 | 92 |
| temporalMatrixMonth | [1–36](proved-temporalMatrixMonth-1.md) | 36 | 72 |
| temporalMatrixTime | [1–46](proved-temporalMatrixTime-1.md) | 46 | 92 |
| temporalMatrixZoned | [1–46](proved-temporalMatrixZoned-1.md) | 46 | 92 |
| temporalMerge | [1–60](proved-temporalMerge-1.md) | 60 | 120 |
| temporalMonth | [1–44](proved-temporalMonth-1.md) | 44 | 88 |
| temporalMonthBound | [1–14](proved-temporalMonthBound-1.md) | 14 | 28 |
| temporalMonthCap | [1–16](proved-temporalMonthCap-1.md) | 16 | 32 |
| temporalMonthExclusion | [1–5](proved-temporalMonthExclusion-1.md) | 5 | 10 |
| temporalMonthGrid | [1–7](proved-temporalMonthGrid-1.md) | 7 | 14 |
| temporalMonthLoop | [1–4](proved-temporalMonthLoop-1.md) | 4 | 8 |
| temporalMonthOverflow | [1–8](proved-temporalMonthOverflow-1.md) | 8 | 16 |
| temporalMonthPriority | [1–5](proved-temporalMonthPriority-1.md) | 5 | 10 |
| temporalMonthReference | [1–4](proved-temporalMonthReference-1.md) | 4 | 8 |
| temporalMonthType | [1–4](proved-temporalMonthType-1.md) | 4 | 8 |
| temporalMoveDate | [1–108](proved-temporalMoveDate-1.md) | 108 | 216 |
| temporalMoveISO | [1–6](proved-temporalMoveISO-1.md) | 6 | 12 |
| temporalMoveMonth | [1–74](proved-temporalMoveMonth-1.md) | 74 | 148 |
| temporalMoveTime | [1–108](proved-temporalMoveTime-1.md) | 108 | 216 |
| temporalMoveZoned | [1–108](proved-temporalMoveZoned-1.md) | 108 | 216 |
| temporalNewRequired | [1–8](proved-temporalNewRequired-1.md) | 8 | 16 |
| temporalNow | [1–15](proved-temporalNow-1.md) | 15 | 30 |
| temporalNudgeLimit | [1–6](proved-temporalNudgeLimit-1.md) | 6 | 12 |
| temporalNumeric | [1–26](proved-temporalNumeric-1.md) | 26 | 52 |
| temporalObserved | [1–20](proved-temporalObserved-1.md) | 20 | 40 |
| temporalOffset | [1–17](proved-temporalOffset-1.md) | 17 | 34 |
| temporalOffsetHelper | [1–19](proved-temporalOffsetHelper-1.md) | 19 | 38 |
| temporalOffsetMismatch | [1–11](proved-temporalOffsetMismatch-1.md) | 11 | 22 |
| temporalOffsetTypes | [1–8](proved-temporalOffsetTypes-1.md) | 8 | 16 |
| temporalOptional | [1–26](proved-temporalOptional-1.md) | 26 | 52 |
| temporalOptionalHelper | [1–9](proved-temporalOptionalHelper-1.md) | 9 | 18 |
| temporalOptions | [1–75](proved-temporalOptions-1.md) | 75 | 150 |
| temporalOrdinal | [1–24](proved-temporalOrdinal-1.md) | 24 | 48 |
| temporalOverflow | [1–20](proved-temporalOverflow-1.md) | 20 | 40 |
| temporalOverflowRead | [1–11](proved-temporalOverflowRead-1.md) | 11 | 22 |
| temporalOverride | [1–1](proved-temporalOverride-1.md) | 1 | 2 |
| temporalPairDate | [1–20](proved-temporalPairDate-1.md) | 20 | 40 |
| temporalPairMonth | [1–20](proved-temporalPairMonth-1.md) | 20 | 40 |
| temporalPairTime | [1–20](proved-temporalPairTime-1.md) | 20 | 40 |
| temporalPairZoned | [1–20](proved-temporalPairZoned-1.md) | 20 | 40 |
| temporalParameters | [1–31](proved-temporalParameters-1.md) | 31 | 62 |
| temporalPartial | [1–18](proved-temporalPartial-1.md) | 18 | 36 |
| temporalPartialAccess | [1–1](proved-temporalPartialAccess-1.md) | 1 | 2 |
| temporalPrecision | [1–8](proved-temporalPrecision-1.md) | 8 | 16 |
| temporalPrecisionCompare | [1–1](proved-temporalPrecisionCompare-1.md) | 1 | 2 |
| temporalPrecisionHelper | [1–111](proved-temporalPrecisionHelper-1.md) | 111 | 222 |
| temporalPrimitiveOptions | [1–17](proved-temporalPrimitiveOptions-1.md) | 17 | 34 |
| temporalProperty | [1–397](proved-temporalProperty-1.md) | 397 | 794 |
| temporalRecord | [1–40](proved-temporalRecord-1.md) | 40 | 80 |
| temporalRecordHelper | [1–48](proved-temporalRecordHelper-1.md) | 48 | 96 |
| temporalRegion | [1–3](proved-temporalRegion-1.md) | 3 | 6 |
| temporalRejectLoop | [1–29](proved-temporalRejectLoop-1.md) | 29 | 58 |
| temporalRejectStrings | [1–9](proved-temporalRejectStrings-1.md) | 9 | 18 |
| temporalRejectText | [1–9](proved-temporalRejectText-1.md) | 9 | 18 |
| temporalRelations | [1–22](proved-temporalRelations-1.md) | 22 | 44 |
| temporalRelativeCalendar | [1–2](proved-temporalRelativeCalendar-1.md) | 2 | 4 |
| temporalRelativeReject | [1–15](proved-temporalRelativeReject-1.md) | 15 | 30 |
| temporalRelativeRound | [1–9](proved-temporalRelativeRound-1.md) | 9 | 18 |
| temporalRelativeShape | [1–5](proved-temporalRelativeShape-1.md) | 5 | 10 |
| temporalRelativeType | [1–2](proved-temporalRelativeType-1.md) | 2 | 4 |
| temporalRelativeZone | [1–12](proved-temporalRelativeZone-1.md) | 12 | 24 |
| temporalReplica | [1–2](proved-temporalReplica-1.md) | 2 | 4 |
| temporalReplicaHelper | [1–5](proved-temporalReplicaHelper-1.md) | 5 | 10 |
| temporalResolution | [1–24](proved-temporalResolution-1.md) | 24 | 48 |
| temporalRound | [1–18](proved-temporalRound-1.md) | 18 | 36 |
| temporalRoundCoercion | [1–5](proved-temporalRoundCoercion-1.md) | 5 | 10 |
| temporalRoundGuard | [1–14](proved-temporalRoundGuard-1.md) | 14 | 28 |
| temporalRoundHelper | [1–18](proved-temporalRoundHelper-1.md) | 18 | 36 |
| temporalRoundUnits | [1–10](proved-temporalRoundUnits-1.md) | 10 | 20 |
| temporalRows | [1–12](proved-temporalRows-1.md) | 12 | 24 |
| temporalSeries | [1–6](proved-temporalSeries-1.md) | 6 | 12 |
| temporalShiftEdge | [1–8](proved-temporalShiftEdge-1.md) | 8 | 16 |
| temporalShiftError | [1–8](proved-temporalShiftError-1.md) | 8 | 16 |
| temporalShiftSeries | [1–36](proved-temporalShiftSeries-1.md) | 36 | 72 |
| temporalShorthand | [1–6](proved-temporalShorthand-1.md) | 6 | 12 |
| temporalSlot | [1–25](proved-temporalSlot-1.md) | 25 | 50 |
| temporalSpan | [1–16](proved-temporalSpan-1.md) | 16 | 32 |
| temporalSpanSeries | [1–48](proved-temporalSpanSeries-1.md) | 48 | 96 |
| temporalStepRound | [1–9](proved-temporalStepRound-1.md) | 9 | 18 |
| temporalStepRoundHelper | [1–16](proved-temporalStepRoundHelper-1.md) | 16 | 32 |
| temporalStringOption | [1–82](proved-temporalStringOption-1.md) | 82 | 164 |
| temporalStringPrecision | [1–83](proved-temporalStringPrecision-1.md) | 83 | 166 |
| temporalStringSeries | [1–20](proved-temporalStringSeries-1.md) | 20 | 40 |
| temporalStringSeriesHelper | [1–10](proved-temporalStringSeriesHelper-1.md) | 10 | 20 |
| temporalStringSum | [1–2](proved-temporalStringSum-1.md) | 2 | 4 |
| temporalStyleCheck | [1–11](proved-temporalStyleCheck-1.md) | 11 | 22 |
| temporalSubclass | [1–45](proved-temporalSubclass-1.md) | 45 | 90 |
| temporalSubsecondShift | [1–4](proved-temporalSubsecondShift-1.md) | 4 | 8 |
| temporalSubsecondShiftPlain | [1–4](proved-temporalSubsecondShiftPlain-1.md) | 4 | 8 |
| temporalSurface | [1–28](proved-temporalSurface-1.md) | 28 | 56 |
| temporalTarget | [1–10](proved-temporalTarget-1.md) | 10 | 20 |
| temporalTargetHelper | [1–6](proved-temporalTargetHelper-1.md) | 6 | 12 |
| temporalText | [1–68](proved-temporalText-1.md) | 68 | 136 |
| temporalTextHelper | [1–76](proved-temporalTextHelper-1.md) | 76 | 152 |
| temporalTimeDesignator | [1–13](proved-temporalTimeDesignator-1.md) | 13 | 26 |
| temporalTimeDesignatorHelper | [1–5](proved-temporalTimeDesignatorHelper-1.md) | 5 | 10 |
| temporalTimeRetry | [1–4](proved-temporalTimeRetry-1.md) | 4 | 8 |
| temporalTimeRetryHelper | [1–5](proved-temporalTimeRetryHelper-1.md) | 5 | 10 |
| temporalTransfer | [1–37](proved-temporalTransfer-1.md) | 37 | 74 |
| temporalTypes | [1–48](proved-temporalTypes-1.md) | 48 | 96 |
| temporalUnitOrder | [1–12](proved-temporalUnitOrder-1.md) | 12 | 24 |
| temporalValueOf | [1–8](proved-temporalValueOf-1.md) | 8 | 16 |
| temporalWall | [1–1](proved-temporalWall-1.md) | 1 | 2 |
| temporalWeekFields | [1–6](proved-temporalWeekFields-1.md) | 6 | 12 |
| temporalWeekGrid | [1–11](proved-temporalWeekGrid-1.md) | 11 | 22 |
| temporalWide | [1–6](proved-temporalWide-1.md) | 6 | 12 |
| temporalWrap | [1–90](proved-temporalWrap-1.md) | 90 | 180 |
| temporalWrong | [1–31](proved-temporalWrong-1.md) | 31 | 62 |
| temporalYear | [1–132](proved-temporalYear-1.md) | 132 | 264 |
| temporalYearTable | [1–12](proved-temporalYearTable-1.md) | 12 | 24 |
| temporalZone | [1–22](proved-temporalZone-1.md) | 22 | 44 |
| temporalZoneBag | [1–30](proved-temporalZoneBag-1.md) | 30 | 60 |
| temporalZonePrototype | [1–6](proved-temporalZonePrototype-1.md) | 6 | 12 |
| temporalZoneTypes | [1–14](proved-temporalZoneTypes-1.md) | 14 | 28 |
| temporalZoneWrong | [1–4](proved-temporalZoneWrong-1.md) | 4 | 8 |
| temporalZonedEvents | [1–4](proved-temporalZonedEvents-1.md) | 4 | 8 |
| thisAccessor | [1–16](proved-thisAccessor-1.md) | 16 | 32 |
| thisAccessorSloppy | [1–2](proved-thisAccessorSloppy-1.md) | 2 | 2 |
| thisAccessorStrict | [1–2](proved-thisAccessorStrict-1.md) | 2 | 2 |
| thisCreated | [1–1](proved-thisCreated-1.md) | 1 | 2 |
| thisCreatedSloppy | [1–10](proved-thisCreatedSloppy-1.md) | 10 | 10 |
| thisCreatedStrict | [1–6](proved-thisCreatedStrict-1.md) | 6 | 6 |
| thisDynamic | [1–6](proved-thisDynamic-1.md) | 6 | 12 |
| thisDynamicSloppy | [1–13](proved-thisDynamicSloppy-1.md) | 13 | 13 |
| thisDynamicStrict | [1–8](proved-thisDynamicStrict-1.md) | 8 | 8 |
| thisForward | [1–30](proved-thisForward-1.md) | 30 | 60 |
| thisForwardSloppy | [1–34](proved-thisForwardSloppy-1.md) | 34 | 34 |
| thisNestSloppy | [1–42](proved-thisNestSloppy-1.md) | 42 | 42 |
| thisNestStrict | [1–24](proved-thisNestStrict-1.md) | 24 | 24 |
| thisReplace | [1–4](proved-thisReplace-1.md) | 4 | 8 |
| thisReplaceSloppy | [1–2](proved-thisReplaceSloppy-1.md) | 2 | 2 |
| throwAlias | [1–2](proved-throwAlias-1.md) | 2 | 4 |
| throwArray | [1–3](proved-throwArray-1.md) | 3 | 6 |
| throwCall | [1–1](proved-throwCall-1.md) | 1 | 2 |
| throwValue | [1–15](proved-throwValue-1.md) | 15 | 30 |
| throwerIntrinsic | [1–13](proved-throwerIntrinsic-1.md) | 13 | 26 |
| throwerIntrinsicHelper | [1–2](proved-throwerIntrinsicHelper-1.md) | 2 | 4 |
| throwerRealm | [1–1](proved-throwerRealm-1.md) | 1 | 2 |
| tryBindings | [1–4](proved-tryBindings-1.md) | 4 | 8 |
| tryCatch | [1–7](proved-tryCatch-1.md) | 7 | 14 |
| tryCompletion | [1–1](proved-tryCompletion-1.md) | 1 | 2 |
| tryDelete | [1–1](proved-tryDelete-1.md) | 1 | 1 |
| tryErrors | [1–2](proved-tryErrors-1.md) | 2 | 4 |
| tryFinally | [1–3](proved-tryFinally-1.md) | 3 | 6 |
| tryForIn | [1–4](proved-tryForIn-1.md) | 4 | 8 |
| tryFunction | [1–3](proved-tryFunction-1.md) | 3 | 6 |
| tryInteger | [1–1](proved-tryInteger-1.md) | 1 | 2 |
| tryLoop | [1–24](proved-tryLoop-1.md) | 24 | 48 |
| tryReceiver | [1–4](proved-tryReceiver-1.md) | 4 | 4 |
| tryScope | [1–5](proved-tryScope-1.md) | 5 | 10 |
| tryScopeEval | [1–1](proved-tryScopeEval-1.md) | 1 | 1 |
| trySwitch | [1–2](proved-trySwitch-1.md) | 2 | 4 |
| tryWith | [1–1](proved-tryWith-1.md) | 1 | 1 |
| typedAnswer | [1–22](proved-typedAnswer-1.md) | 22 | 44 |
| typedAnswerAny | [1–4](proved-typedAnswerAny-1.md) | 4 | 8 |
| typedAnswerBool | [1–8](proved-typedAnswerBool-1.md) | 8 | 16 |
| typedArrayBigConversion | [1–3](proved-typedArrayBigConversion-1.md) | 3 | 6 |
| typedArrayBrand | [1–133](proved-typedArrayBrand-1.md) | 133 | 266 |
| typedArrayConcrete | [1–22](proved-typedArrayConcrete-1.md) | 22 | 44 |
| typedArrayConcreteConstructor | [1–11](proved-typedArrayConcreteConstructor-1.md) | 11 | 22 |
| typedArrayConcreteProperty | [1–38](proved-typedArrayConcreteProperty-1.md) | 38 | 76 |
| typedArrayConstructor | [1–33](proved-typedArrayConstructor-1.md) | 33 | 66 |
| typedArrayConversion | [1–8](proved-typedArrayConversion-1.md) | 8 | 16 |
| typedArrayDelete | [1–1](proved-typedArrayDelete-1.md) | 1 | 2 |
| typedArrayDeleteDetach | [1–5](proved-typedArrayDeleteDetach-1.md) | 5 | 10 |
| typedArrayDeleteSloppy | [1–12](proved-typedArrayDeleteSloppy-1.md) | 12 | 12 |
| typedArrayDeleteStrict | [1–12](proved-typedArrayDeleteStrict-1.md) | 12 | 12 |
| typedArrayDetach | [1–62](proved-typedArrayDetach-1.md) | 62 | 124 |
| typedArrayDirectWrite | [1–7](proved-typedArrayDirectWrite-1.md) | 7 | 14 |
| typedArrayIndex | [1–28](proved-typedArrayIndex-1.md) | 28 | 56 |
| typedArrayIndexDetach | [1–8](proved-typedArrayIndexDetach-1.md) | 8 | 16 |
| typedArrayIndexRealm | [1–12](proved-typedArrayIndexRealm-1.md) | 12 | 24 |
| typedArrayInheritance | [1–86](proved-typedArrayInheritance-1.md) | 86 | 172 |
| typedArrayOrdinary | [1–32](proved-typedArrayOrdinary-1.md) | 32 | 64 |
| typedArrayOrdinaryDetach | [1–19](proved-typedArrayOrdinaryDetach-1.md) | 19 | 38 |
| typedArrayProperty | [1–119](proved-typedArrayProperty-1.md) | 119 | 238 |
| typedArrayPropertyReverse | [1–3](proved-typedArrayPropertyReverse-1.md) | 3 | 6 |
| typedArrayResize | [1–50](proved-typedArrayResize-1.md) | 50 | 100 |
| typedArrayUpdate | [1–47](proved-typedArrayUpdate-1.md) | 47 | 94 |
| typedArrayUpdateDetach | [1–10](proved-typedArrayUpdateDetach-1.md) | 10 | 20 |
| typedAttempt | [1–11](proved-typedAttempt-1.md) | 11 | 22 |
| typedCallback | [1–112](proved-typedCallback-1.md) | 112 | 224 |
| typedCallbackChange | [1–28](proved-typedCallbackChange-1.md) | 28 | 56 |
| typedCallbackCount | [1–4](proved-typedCallbackCount-1.md) | 4 | 8 |
| typedCallbackDetach | [1–12](proved-typedCallbackDetach-1.md) | 12 | 24 |
| typedCallbackExtra | [1–22](proved-typedCallbackExtra-1.md) | 22 | 44 |
| typedCallbackGate | [1–22](proved-typedCallbackGate-1.md) | 22 | 44 |
| typedCallbackLength | [1–18](proved-typedCallbackLength-1.md) | 18 | 36 |
| typedCallbackPredicate | [1–8](proved-typedCallbackPredicate-1.md) | 8 | 16 |
| typedCallbackThisSloppy | [1–8](proved-typedCallbackThisSloppy-1.md) | 8 | 8 |
| typedCallbackThisStrict | [1–8](proved-typedCallbackThisStrict-1.md) | 8 | 8 |
| typedChange | [1–3](proved-typedChange-1.md) | 3 | 6 |
| typedChangeBorrow | [1–1](proved-typedChangeBorrow-1.md) | 1 | 2 |
| typedChangeInvalid | [1–2](proved-typedChangeInvalid-1.md) | 2 | 4 |
| typedChangeKind | [1–3](proved-typedChangeKind-1.md) | 3 | 6 |
| typedChangeLength | [1–3](proved-typedChangeLength-1.md) | 3 | 6 |
| typedChangePreserves | [1–3](proved-typedChangePreserves-1.md) | 3 | 6 |
| typedCopyOffset | [1–1](proved-typedCopyOffset-1.md) | 1 | 2 |
| typedCtorBacked | [1–2](proved-typedCtorBacked-1.md) | 2 | 4 |
| typedCtorBuffer | [1–68](proved-typedCtorBuffer-1.md) | 68 | 136 |
| typedCtorCopy | [1–13](proved-typedCtorCopy-1.md) | 13 | 26 |
| typedCtorDetach | [1–6](proved-typedCtorDetach-1.md) | 6 | 12 |
| typedCtorIndex | [1–10](proved-typedCtorIndex-1.md) | 10 | 20 |
| typedCtorNew | [1–36](proved-typedCtorNew-1.md) | 36 | 72 |
| typedCtorObject | [1–5](proved-typedCtorObject-1.md) | 5 | 10 |
| typedCtorPop | [1–1](proved-typedCtorPop-1.md) | 1 | 2 |
| typedCtorProto | [1–34](proved-typedCtorProto-1.md) | 34 | 68 |
| typedCtorRealm | [1–12](proved-typedCtorRealm-1.md) | 12 | 24 |
| typedCtorSubclass | [1–1](proved-typedCtorSubclass-1.md) | 1 | 2 |
| typedDefineClosed | [1–4](proved-typedDefineClosed-1.md) | 4 | 8 |
| typedDefineNumeric | [1–2](proved-typedDefineNumeric-1.md) | 2 | 4 |
| typedDefineOrdinary | [1–6](proved-typedDefineOrdinary-1.md) | 6 | 12 |
| typedDefineResize | [1–2](proved-typedDefineResize-1.md) | 2 | 4 |
| typedDefineSeries | [1–2](proved-typedDefineSeries-1.md) | 2 | 4 |
| typedFillCoerce | [1–3](proved-typedFillCoerce-1.md) | 3 | 6 |
| typedFilterDetach | [1–2](proved-typedFilterDetach-1.md) | 2 | 4 |
| typedFilterDraftDetach | [1–1](proved-typedFilterDraftDetach-1.md) | 1 | 2 |
| typedFilterDraftShrink | [1–1](proved-typedFilterDraftShrink-1.md) | 1 | 2 |
| typedFilterOrder | [1–4](proved-typedFilterOrder-1.md) | 4 | 8 |
| typedFreeze | [1–1](proved-typedFreeze-1.md) | 1 | 2 |
| typedFromDetach | [1–3](proved-typedFromDetach-1.md) | 3 | 6 |
| typedFromShrink | [1–3](proved-typedFromShrink-1.md) | 3 | 6 |
| typedFromTruncate | [1–1](proved-typedFromTruncate-1.md) | 1 | 2 |
| typedGetter | [1–15](proved-typedGetter-1.md) | 15 | 30 |
| typedHas | [1–4](proved-typedHas-1.md) | 4 | 8 |
| typedImmutableAtomic | [1–9](proved-typedImmutableAtomic-1.md) | 9 | 18 |
| typedImmutableBufferBrand | [1–3](proved-typedImmutableBufferBrand-1.md) | 3 | 6 |
| typedImmutableBufferConstructor | [1–2](proved-typedImmutableBufferConstructor-1.md) | 2 | 4 |
| typedImmutableBufferConversions | [1–2](proved-typedImmutableBufferConversions-1.md) | 2 | 4 |
| typedImmutableBufferCopy | [1–2](proved-typedImmutableBufferCopy-1.md) | 2 | 4 |
| typedImmutableBufferDetach | [1–1](proved-typedImmutableBufferDetach-1.md) | 1 | 2 |
| typedImmutableBufferMethod | [1–6](proved-typedImmutableBufferMethod-1.md) | 6 | 12 |
| typedImmutableBufferProtect | [1–3](proved-typedImmutableBufferProtect-1.md) | 3 | 6 |
| typedImmutableBufferReentry | [1–1](proved-typedImmutableBufferReentry-1.md) | 1 | 2 |
| typedImmutableBufferSlice | [1–2](proved-typedImmutableBufferSlice-1.md) | 2 | 4 |
| typedImmutableBufferSliceDetach | [1–4](proved-typedImmutableBufferSliceDetach-1.md) | 4 | 8 |
| typedImmutableBufferSurface | [1–3](proved-typedImmutableBufferSurface-1.md) | 3 | 6 |
| typedImmutableCreate | [1–2](proved-typedImmutableCreate-1.md) | 2 | 4 |
| typedImmutableDataView | [1–11](proved-typedImmutableDataView-1.md) | 11 | 22 |
| typedImmutableDefine | [1–1](proved-typedImmutableDefine-1.md) | 1 | 2 |
| typedImmutableDescriptor | [1–1](proved-typedImmutableDescriptor-1.md) | 1 | 2 |
| typedImmutableGate | [1–5](proved-typedImmutableGate-1.md) | 5 | 10 |
| typedImmutableSpecies | [1–3](proved-typedImmutableSpecies-1.md) | 3 | 6 |
| typedInput | [1–10](proved-typedInput-1.md) | 10 | 20 |
| typedInputBig | [1–7](proved-typedInputBig-1.md) | 7 | 14 |
| typedInputCells | [1–6](proved-typedInputCells-1.md) | 6 | 12 |
| typedInputHooks | [1–10](proved-typedInputHooks-1.md) | 10 | 20 |
| typedInputWidth | [1–2](proved-typedInputWidth-1.md) | 2 | 4 |
| typedInternal | [1–4](proved-typedInternal-1.md) | 4 | 8 |
| typedIterCore | [1–10](proved-typedIterCore-1.md) | 10 | 20 |
| typedIterPair | [1–2](proved-typedIterPair-1.md) | 2 | 4 |
| typedJoin | [1–10](proved-typedJoin-1.md) | 10 | 20 |
| typedJoinDetach | [1–2](proved-typedJoinDetach-1.md) | 2 | 4 |
| typedJoinGrowth | [1–2](proved-typedJoinGrowth-1.md) | 2 | 4 |
| typedJoinOnce | [1–1](proved-typedJoinOnce-1.md) | 1 | 2 |
| typedLocale | [1–14](proved-typedLocale-1.md) | 14 | 28 |
| typedLocaleCapture | [1–2](proved-typedLocaleCapture-1.md) | 2 | 4 |
| typedLocaleFormat | [1–4](proved-typedLocaleFormat-1.md) | 4 | 8 |
| typedLocaleTag | [1–4](proved-typedLocaleTag-1.md) | 4 | 8 |
| typedMixedSet | [1–1](proved-typedMixedSet-1.md) | 1 | 2 |
| typedNaNCompare | [1–3](proved-typedNaNCompare-1.md) | 3 | 6 |
| typedNaNCopy | [1–2](proved-typedNaNCopy-1.md) | 2 | 4 |
| typedNaNOrigin | [1–2](proved-typedNaNOrigin-1.md) | 2 | 4 |
| typedOfEdit | [1–1](proved-typedOfEdit-1.md) | 1 | 2 |
| typedOtherSet | [1–8](proved-typedOtherSet-1.md) | 8 | 16 |
| typedOwnDetach | [1–2](proved-typedOwnDetach-1.md) | 2 | 4 |
| typedOwnInfinity | [1–2](proved-typedOwnInfinity-1.md) | 2 | 2 |
| typedOwnKeys | [1–8](proved-typedOwnKeys-1.md) | 8 | 16 |
| typedOwnResize | [1–4](proved-typedOwnResize-1.md) | 4 | 8 |
| typedPredicateDetach | [1–8](proved-typedPredicateDetach-1.md) | 8 | 16 |
| typedRABAt | [1–2](proved-typedRABAt-1.md) | 2 | 4 |
| typedRABBackward | [1–1](proved-typedRABBackward-1.md) | 1 | 2 |
| typedRABBatch | [1–3](proved-typedRABBatch-1.md) | 3 | 6 |
| typedRABBound | [1–1](proved-typedRABBound-1.md) | 1 | 2 |
| typedRABCallback | [1–22](proved-typedRABCallback-1.md) | 22 | 44 |
| typedRABCopy | [1–2](proved-typedRABCopy-1.md) | 2 | 4 |
| typedRABExhausted | [1–2](proved-typedRABExhausted-1.md) | 2 | 4 |
| typedRABFill | [1–1](proved-typedRABFill-1.md) | 1 | 2 |
| typedRABFillOne | [1–1](proved-typedRABFillOne-1.md) | 1 | 2 |
| typedRABFloat | [1–3](proved-typedRABFloat-1.md) | 3 | 6 |
| typedRABIterator | [1–6](proved-typedRABIterator-1.md) | 6 | 12 |
| typedRABLength | [1–7](proved-typedRABLength-1.md) | 7 | 14 |
| typedRABLocate | [1–4](proved-typedRABLocate-1.md) | 4 | 8 |
| typedRABMapSpecies | [1–2](proved-typedRABMapSpecies-1.md) | 2 | 4 |
| typedRABOffset | [1–1](proved-typedRABOffset-1.md) | 1 | 2 |
| typedRABOrigin | [1–1](proved-typedRABOrigin-1.md) | 1 | 2 |
| typedRABProbe | [1–5](proved-typedRABProbe-1.md) | 5 | 10 |
| typedRABProbeDirect | [1–2](proved-typedRABProbeDirect-1.md) | 2 | 4 |
| typedRABProbeHelpers | [1–2](proved-typedRABProbeHelpers-1.md) | 2 | 4 |
| typedRABPrototype | [1–1](proved-typedRABPrototype-1.md) | 1 | 2 |
| typedRABRestored | [1–2](proved-typedRABRestored-1.md) | 2 | 4 |
| typedRABResult | [1–2](proved-typedRABResult-1.md) | 2 | 4 |
| typedRABSetSource | [1–1](proved-typedRABSetSource-1.md) | 1 | 2 |
| typedRABSetTarget | [1–1](proved-typedRABSetTarget-1.md) | 1 | 2 |
| typedRABSlice | [1–2](proved-typedRABSlice-1.md) | 2 | 4 |
| typedRABSpan | [1–2](proved-typedRABSpan-1.md) | 2 | 4 |
| typedRABSpecies | [1–1](proved-typedRABSpecies-1.md) | 1 | 2 |
| typedRABStable | [1–6](proved-typedRABStable-1.md) | 6 | 12 |
| typedRABStableArray | [1–3](proved-typedRABStableArray-1.md) | 3 | 6 |
| typedRABTracking | [1–3](proved-typedRABTracking-1.md) | 3 | 6 |
| typedRABViews | [1–3](proved-typedRABViews-1.md) | 3 | 6 |
| typedRABWindow | [1–2](proved-typedRABWindow-1.md) | 2 | 4 |
| typedRABZero | [1–1](proved-typedRABZero-1.md) | 1 | 2 |
| typedRange | [1–28](proved-typedRange-1.md) | 28 | 56 |
| typedRangeDetach | [1–6](proved-typedRangeDetach-1.md) | 6 | 12 |
| typedRangeFill | [1–10](proved-typedRangeFill-1.md) | 10 | 20 |
| typedRangeGate | [1–24](proved-typedRangeGate-1.md) | 24 | 48 |
| typedRangeReturn | [1–10](proved-typedRangeReturn-1.md) | 10 | 20 |
| typedRelative | [1–8](proved-typedRelative-1.md) | 8 | 16 |
| typedReverse | [1–2](proved-typedReverse-1.md) | 2 | 4 |
| typedReverseLength | [1–2](proved-typedReverseLength-1.md) | 2 | 4 |
| typedReverseProps | [1–2](proved-typedReverseProps-1.md) | 2 | 4 |
| typedReverseViews | [1–2](proved-typedReverseViews-1.md) | 2 | 4 |
| typedSearch | [1–63](proved-typedSearch-1.md) | 63 | 126 |
| typedSearchDetach | [1–12](proved-typedSearchDetach-1.md) | 12 | 24 |
| typedSearchNaN | [1–3](proved-typedSearchNaN-1.md) | 3 | 6 |
| typedSetBigInt | [1–7](proved-typedSetBigInt-1.md) | 7 | 14 |
| typedSetCastResize | [1–1](proved-typedSetCastResize-1.md) | 1 | 2 |
| typedSetCoerce | [1–2](proved-typedSetCoerce-1.md) | 2 | 4 |
| typedSetContent | [1–3](proved-typedSetContent-1.md) | 3 | 6 |
| typedSetDetach | [1–8](proved-typedSetDetach-1.md) | 8 | 16 |
| typedSetEffects | [1–10](proved-typedSetEffects-1.md) | 10 | 20 |
| typedSetGate | [1–22](proved-typedSetGate-1.md) | 22 | 44 |
| typedSetLate | [1–1](proved-typedSetLate-1.md) | 1 | 2 |
| typedSetOffset | [1–6](proved-typedSetOffset-1.md) | 6 | 12 |
| typedSetPayload | [1–1](proved-typedSetPayload-1.md) | 1 | 2 |
| typedSetPrimitive | [1–2](proved-typedSetPrimitive-1.md) | 2 | 4 |
| typedSetResize | [1–4](proved-typedSetResize-1.md) | 4 | 8 |
| typedSetRetry | [1–2](proved-typedSetRetry-1.md) | 2 | 4 |
| typedSetSameResize | [1–1](proved-typedSetSameResize-1.md) | 1 | 2 |
| typedSetSlots | [1–10](proved-typedSetSlots-1.md) | 10 | 20 |
| typedSetTables | [1–12](proved-typedSetTables-1.md) | 12 | 24 |
| typedSetWidth | [1–2](proved-typedSetWidth-1.md) | 2 | 4 |
| typedSliceAlias | [1–1](proved-typedSliceAlias-1.md) | 1 | 2 |
| typedSliceCast | [1–2](proved-typedSliceCast-1.md) | 2 | 4 |
| typedSliceDetach | [1–12](proved-typedSliceDetach-1.md) | 12 | 24 |
| typedSort | [1–3](proved-typedSort-1.md) | 3 | 6 |
| typedSortExplicit | [1–2](proved-typedSortExplicit-1.md) | 2 | 4 |
| typedSortGate | [1–4](proved-typedSortGate-1.md) | 4 | 8 |
| typedSortLength | [1–2](proved-typedSortLength-1.md) | 2 | 4 |
| typedSortPrimitive | [1–2](proved-typedSortPrimitive-1.md) | 2 | 4 |
| typedSortResize | [1–2](proved-typedSortResize-1.md) | 2 | 4 |
| typedSortStable | [1–1](proved-typedSortStable-1.md) | 1 | 2 |
| typedSortValues | [1–2](proved-typedSortValues-1.md) | 2 | 4 |
| typedSpeciesCount | [1–12](proved-typedSpeciesCount-1.md) | 12 | 24 |
| typedSpeciesDefault | [1–24](proved-typedSpeciesDefault-1.md) | 24 | 48 |
| typedSpeciesDestination | [1–6](proved-typedSpeciesDestination-1.md) | 6 | 12 |
| typedSpeciesGate | [1–46](proved-typedSpeciesGate-1.md) | 46 | 92 |
| typedSpeciesIdentity | [1–16](proved-typedSpeciesIdentity-1.md) | 16 | 32 |
| typedSpeciesInherited | [1–8](proved-typedSpeciesInherited-1.md) | 8 | 16 |
| typedSpeciesResize | [1–6](proved-typedSpeciesResize-1.md) | 6 | 12 |
| typedStaticAbrupt | [1–4](proved-typedStaticAbrupt-1.md) | 4 | 8 |
| typedStaticCustom | [1–8](proved-typedStaticCustom-1.md) | 8 | 16 |
| typedStaticGate | [1–37](proved-typedStaticGate-1.md) | 37 | 74 |
| typedStaticMap | [1–4](proved-typedStaticMap-1.md) | 4 | 8 |
| typedStaticMapSloppy | [1–2](proved-typedStaticMapSloppy-1.md) | 2 | 2 |
| typedStaticMapStrict | [1–2](proved-typedStaticMapStrict-1.md) | 2 | 2 |
| typedStaticValues | [1–30](proved-typedStaticValues-1.md) | 30 | 60 |
| typedSubDetach | [1–1](proved-typedSubDetach-1.md) | 1 | 2 |
| typedTransform | [1–12](proved-typedTransform-1.md) | 12 | 24 |
| typedTransformCompare | [1–4](proved-typedTransformCompare-1.md) | 4 | 8 |
| typedViewLength | [1–12](proved-typedViewLength-1.md) | 12 | 24 |
| typedWindow | [1–16](proved-typedWindow-1.md) | 16 | 32 |
| typedWindowAlias | [1–4](proved-typedWindowAlias-1.md) | 4 | 8 |
| typedWindowAliasValues | [1–4](proved-typedWindowAliasValues-1.md) | 4 | 8 |
| typedWindowDiff | [1–4](proved-typedWindowDiff-1.md) | 4 | 8 |
| typedWindowGate | [1–16](proved-typedWindowGate-1.md) | 16 | 32 |
| typedWindowSizes | [1–8](proved-typedWindowSizes-1.md) | 8 | 16 |
| typedWithCalls | [1–3](proved-typedWithCalls-1.md) | 3 | 6 |
| typedWithDraftShrink | [1–2](proved-typedWithDraftShrink-1.md) | 2 | 4 |
| typedWithEdit | [1–2](proved-typedWithEdit-1.md) | 2 | 4 |
| typedWithExtend | [1–1](proved-typedWithExtend-1.md) | 1 | 2 |
| typedWithResize | [1–1](proved-typedWithResize-1.md) | 1 | 2 |
| typedWithShrink | [1–2](proved-typedWithShrink-1.md) | 2 | 4 |
| typedWithValues | [1–3](proved-typedWithValues-1.md) | 3 | 6 |
| uint8Brand | [1–2](proved-uint8Brand-1.md) | 2 | 4 |
| uint8Decode | [1–2](proved-uint8Decode-1.md) | 2 | 4 |
| uint8DecodeArray | [1–12](proved-uint8DecodeArray-1.md) | 12 | 24 |
| uint8Encode | [1–4](proved-uint8Encode-1.md) | 4 | 8 |
| uint8Factory | [1–2](proved-uint8Factory-1.md) | 2 | 4 |
| uint8Guard | [1–4](proved-uint8Guard-1.md) | 4 | 8 |
| uint8GuardConstructor | [1–6](proved-uint8GuardConstructor-1.md) | 6 | 12 |
| uint8GuardDetach | [1–4](proved-uint8GuardDetach-1.md) | 4 | 8 |
| uint8Hex | [1–5](proved-uint8Hex-1.md) | 5 | 10 |
| uint8HexArray | [1–5](proved-uint8HexArray-1.md) | 5 | 10 |
| uint8Limit | [1–1](proved-uint8Limit-1.md) | 1 | 2 |
| uint8Options | [1–2](proved-uint8Options-1.md) | 2 | 4 |
| unicodeBindings | [1–32](proved-unicodeBindings-1.md) | 32 | 64 |
| unicodeDeclarations | [1–112](proved-unicodeDeclarations-1.md) | 112 | 224 |
| unicodeSets | [1–191](proved-unicodeSets-1.md) | 191 | 382 |
| unmapped | [1–4](proved-unmapped-1.md) | 4 | 7 |
| unmappedProperties | [1–1](proved-unmappedProperties-1.md) | 1 | 1 |
| update | [1–56](proved-update-1.md) | 56 | 112 |
| updateAccess | [1–16](proved-updateAccess-1.md) | 16 | 32 |
| updateCoerce | [1–4](proved-updateCoerce-1.md) | 4 | 8 |
| updateEnv | [1–16](proved-updateEnv-1.md) | 16 | 16 |
| uriAscii | [1–4](proved-uriAscii-1.md) | 4 | 8 |
| uriBinding | [1–24](proved-uriBinding-1.md) | 24 | 48 |
| uriBindingProperty | [1–4](proved-uriBindingProperty-1.md) | 4 | 8 |
| uriHex | [1–16](proved-uriHex-1.md) | 16 | 32 |
| uriHooks | [1–4](proved-uriHooks-1.md) | 4 | 8 |
| uriLiteral | [1–27](proved-uriLiteral-1.md) | 27 | 54 |
| uriOctets | [1–6](proved-uriOctets-1.md) | 6 | 12 |
| uriReject | [1–46](proved-uriReject-1.md) | 46 | 92 |
| uriSurrogates | [1–10](proved-uriSurrogates-1.md) | 10 | 20 |
| uriUnits | [1–8](proved-uriUnits-1.md) | 8 | 16 |
| uriUnitsRaw | [1–2](proved-uriUnitsRaw-1.md) | 2 | 4 |
| uriWrite | [1–10](proved-uriWrite-1.md) | 10 | 20 |
| usingAborted | [1–2](proved-usingAborted-1.md) | 2 | 4 |
| usingAbortedAsync | [1–4](proved-usingAbortedAsync-1.md) | 4 | 8 |
| usingAccess | [1–5](proved-usingAccess-1.md) | 5 | 10 |
| usingAccessAsync | [1–10](proved-usingAccessAsync-1.md) | 10 | 20 |
| usingAccessOrder | [1–3](proved-usingAccessOrder-1.md) | 3 | 6 |
| usingCheckpoint | [1–2](proved-usingCheckpoint-1.md) | 2 | 4 |
| usingConstant | [1–2](proved-usingConstant-1.md) | 2 | 4 |
| usingConstantAsync | [1–1](proved-usingConstantAsync-1.md) | 1 | 2 |
| usingEval | [1–1](proved-usingEval-1.md) | 1 | 2 |
| usingEvalAsync | [1–1](proved-usingEvalAsync-1.md) | 1 | 2 |
| usingInvalid | [1–5](proved-usingInvalid-1.md) | 5 | 10 |
| usingInvalidAsync | [1–8](proved-usingInvalidAsync-1.md) | 8 | 16 |
| usingLookaheadDraft | [1–6](proved-usingLookaheadDraft-1.md) | 6 | 12 |
| usingLoop | [1–2](proved-usingLoop-1.md) | 2 | 4 |
| usingLoopAsync | [1–4](proved-usingLoopAsync-1.md) | 4 | 8 |
| usingName | [1–5](proved-usingName-1.md) | 5 | 10 |
| usingNameAsync | [1–5](proved-usingNameAsync-1.md) | 5 | 10 |
| usingOrder | [1–3](proved-usingOrder-1.md) | 3 | 6 |
| usingOrderAsync | [1–3](proved-usingOrderAsync-1.md) | 3 | 6 |
| usingScope | [1–9](proved-usingScope-1.md) | 9 | 18 |
| usingScopeAsync | [1–12](proved-usingScopeAsync-1.md) | 12 | 24 |
| usingShadow | [1–1](proved-usingShadow-1.md) | 1 | 2 |
| usingShadowAsync | [1–1](proved-usingShadowAsync-1.md) | 1 | 2 |
| usingSuspend | [1–3](proved-usingSuspend-1.md) | 3 | 6 |
| usingSyntax | [1–1](proved-usingSyntax-1.md) | 1 | 2 |
| usingSyntaxAsync | [1–1](proved-usingSyntaxAsync-1.md) | 1 | 2 |
| usingSyntaxSloppy | [1–1](proved-usingSyntaxSloppy-1.md) | 1 | 1 |
| usingSyntaxSloppyAsync | [1–1](proved-usingSyntaxSloppyAsync-1.md) | 1 | 1 |
| usingThen | [1–1](proved-usingThen-1.md) | 1 | 2 |
| usingThrow | [1–2](proved-usingThrow-1.md) | 2 | 4 |
| usingThrowAsync | [1–2](proved-usingThrowAsync-1.md) | 2 | 4 |
| valueChoice | [1–20](proved-valueChoice-1.md) | 20 | 40 |
| valueScripts | [1–296](proved-valueScripts-1.md) | 296 | 592 |
| variableFrame | [1–3](proved-variableFrame-1.md) | 3 | 6 |
| variableGlobal | [1–3](proved-variableGlobal-1.md) | 3 | 6 |
| variableGlobalSloppy | [1–1](proved-variableGlobalSloppy-1.md) | 1 | 1 |
| variableHoist | [1–5](proved-variableHoist-1.md) | 5 | 10 |
| variableHoistEval | [1–1](proved-variableHoistEval-1.md) | 1 | 1 |
| weakConstruct | [1–3](proved-weakConstruct-1.md) | 3 | 6 |
| weakFresh | [1–3](proved-weakFresh-1.md) | 3 | 6 |
| weakLife | [1–33](proved-weakLife-1.md) | 33 | 66 |
| weakTarget | [1–6](proved-weakTarget-1.md) | 6 | 12 |
| whileAbrupt | [1–6](proved-whileAbrupt-1.md) | 6 | 12 |
| whileEval | [1–8](proved-whileEval-1.md) | 8 | 16 |
| whileGuard | [1–10](proved-whileGuard-1.md) | 10 | 20 |
| whileLabel | [1–8](proved-whileLabel-1.md) | 8 | 16 |
| whiteScript | [1–25](proved-whiteScript-1.md) | 25 | 50 |
| whiteScriptEval | [1–17](proved-whiteScriptEval-1.md) | 17 | 34 |
| withCapture | [1–14](proved-withCapture-1.md) | 14 | 14 |
| withCaptureEval | [1–1](proved-withCaptureEval-1.md) | 1 | 1 |
| withConstructorRejected | [1–2](proved-withConstructorRejected-1.md) | 2 | 2 |
| withConstructorStrict | [1–1](proved-withConstructorStrict-1.md) | 1 | 1 |
| withEval | [1–12](proved-withEval-1.md) | 12 | 12 |
| withMaskSloppy | [1–10](proved-withMaskSloppy-1.md) | 10 | 10 |
| withScope | [1–106](proved-withScope-1.md) | 106 | 106 |
| withScopeTail | [1–2](proved-withScopeTail-1.md) | 2 | 2 |
| withStatement | [1–3](proved-withStatement-1.md) | 3 | 3 |
| withTyped | [1–1](proved-withTyped-1.md) | 1 | 1 |
| wordTable | [1–1](proved-wordTable-1.md) | 1 | 2 |
| wrapperBindings | [1–4](proved-wrapperBindings-1.md) | 4 | 8 |
| wrapperConversion | [1–2](proved-wrapperConversion-1.md) | 2 | 4 |
| wrapperInheritance | [1–20](proved-wrapperInheritance-1.md) | 20 | 40 |
| wrapperTag | [1–8](proved-wrapperTag-1.md) | 8 | 16 |
| write | [1–400](proved-write-1.md) | 400 | 709 |
| write | [401–428](proved-write-2.md) | 28 | 52 |
| writeCompare | [1–2](proved-writeCompare-1.md) | 2 | 4 |
| writeCompareProperties | [1–6](proved-writeCompareProperties-1.md) | 6 | 12 |
| writeProperties | [1–52](proved-writeProperties-1.md) | 52 | 102 |
| yieldAssignment | [1–48](proved-yieldAssignment-1.md) | 48 | 96 |
| yieldDelegate | [1–39](proved-yieldDelegate-1.md) | 39 | 78 |
| yieldIdentifierSloppy | [1–8](proved-yieldIdentifierSloppy-1.md) | 8 | 8 |
| yieldLiteral | [1–2](proved-yieldLiteral-1.md) | 2 | 4 |
| yieldOperand | [1–2](proved-yieldOperand-1.md) | 2 | 4 |
| yieldRelation | [1–2](proved-yieldRelation-1.md) | 2 | 4 |
| yieldSpread | [1–24](proved-yieldSpread-1.md) | 24 | 48 |
| yieldSpreadCompare | [1–12](proved-yieldSpreadCompare-1.md) | 12 | 24 |
| yieldWith | [1–1](proved-yieldWith-1.md) | 1 | 1 |
