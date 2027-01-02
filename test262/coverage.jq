# Compile each group separately to stay below jq’s per-function bytecode limit.
# Every group runs against the same receipt and must succeed.
# The parser and the VM must agree on the same case and every goal.
# Canonical order at the Lean boundary is checked before serialization.
def stopsBeforeEntry:
  .modes as $modes | (.audit | keys) as $keys |
  ($keys[0] | split(".")[0]) as $id |
  ($id | test("^Case[0-9]+$")) and
  (if .profile == "moduleErrors" then $modes == ["module"]
   elif .profile == "rawErrors" then $modes == ["raw"]
   else $modes == ["sloppy"] or $modes == ["strict"] or $modes == ["sloppy","strict"] end) and
  ($keys == ([$modes[] | ($id + "." + .), ($id + "." + . + "Stop")] | sort)) and
  all(.audit[]; . == [] or . == ["propext"]);

# Negative scripts retain their particular modes and module graphs
# retain the link or runtime error as a separate execution result.
def failedExecution($flow):
  .profile as $family | .modes as $modes | (.audit | keys) as $keys |
  ($keys[0] | split(".")[0]) as $id |
  ($flow | has($family)) and ($id | test("^Case[0-9]+$")) and
  (if $family == "runtime" then
     $modes == ["sloppy"] or $modes == ["strict"] or $modes == ["raw"] or $modes == ["sloppy","strict"]
   else ($family == "resolution" or $family == "moduleRuntime") and $modes == ["module"] end) and
  ($keys == ([$modes[] | ($id + "." + .), ($id + "." + . + "Run")] | sort)) and
  all(.audit[]; . == [] or . == ["propext"]);

# Neither a composed disagreement nor a kernel-only file counts as a
# match. Both theorems share a source index, regardless of mode count.
def sourceEvidence($flow):
  .profile as $family | (.audit | keys) as $keys |
  ($keys[0] | split(".")[0]) as $id |
  ($id | test("^Case[0-9]+$")) and
  (if ($flow | has($family)) then $keys == [($id + ".composed"), ($id + ".proved")]
   else $keys == [($id + ".proved")] end) and
  all(.audit[]; . == [] or . == ["propext"]);

# Some discrepancy profiles have exactly two files. Their path and
# source identity must remain distinct as new proof goals are added.
def pairedDifferences($flow; $family; $modes):
  [.differences.proofs[] | select(.profile == $family)] as $rows |
  ($rows | length) == 2 and ([$rows[].path] | unique | length) == 2 and
  ([$rows[].audit | keys[0] | split(".")[0]] | unique | length) == 2 and
  all($rows[]; .modes == $modes and sourceEvidence($flow));

# Unobserved programs have the same proof obligations. The per-profile
# clauses below pin the mode, path, count and dependency restrictions.
def kernelEvidence($flow):
  all(.kernelOnly.proofs[];
    (if .profile == "resourceErrors" then stopsBeforeEntry
     else sourceEvidence($flow) end)
    or error("unexpected kernel-only audit for " + .profile + " in " + .path));

def checkedEarlyErrors:
  .summary.earlyErrors as $early |
  ($early.profiles | length) == 19 and
  $early.files == .summary.phases.parse.proved and
  $early.variants == .summary.phases.parse.provedVariants and
  ([.proofs[] | select(.profile as $key | $early.profiles | has($key))] as $rows |
    ($rows | length) == $early.files and
    ([$rows[].modes | length] | add) == $early.variants and
    all($rows[]; stopsBeforeEntry) and
    all($rows | group_by(.profile)[]; . as $group |
      $early.profiles[$group[0].profile] ==
        {files: ($group | length), variants: ([$group[].modes | length] | add)})) and
  all((.kernelOnly.proofs[], .differences.proofs[]);
    if (.profile as $key | $early.profiles | has($key)) then stopsBeforeEntry else true end);

def checkedDiagnostic:
  (.audit | keys) as $keys | ($keys[0] | split(".")[0]) as $id |
  ($id | test("^Case[0-9]+$")) and
  ($keys == ((if .profile == "asyncChainRejected" then ["diagnostic","reactions"]
              elif .profile == "dynamicDiagnostic" or .profile == "dynamicDiagnosticSloppy"
                or .profile == "promiseTailRejected"
                or .profile == "promiseTailAsyncRejected"
                or .profile == "promiseIdentityRejected"
                or .profile == "promiseFlowRejected"
                or .profile == "promiseStaticRejected"
                or .profile == "bufferLimit"
              then ["composed","diagnostic"]
              else ["diagnostic"] end) | map($id + "." + .))) and
  all(.audit[]; . == [] or . == ["propext"]);

def summaryAndTools:
  def temporalGroup:
    startswith("temporal") or . == "intlDurationTemporal" or . == "intlTemporalEra" or . == "intlTemporalOverlap" or . == "intlTemporalStyle" or . == "intlTemporalZoneParts" or . == "intlTemporalZone" or . == "intlTemporalLongDay" or . == "intlCalendarFuture" or . == "intlCalendarOverride" or . == "intlLunarFieldsTemporal" or . == "intlLunarCompare" or . == "intlDateKind" or . == "intlDateZoned" or . == "intlDateCalendar" or . == "intlDatePlainParts" or . == "intlDatePlainText" or . == "intlDurationTemporalParts";
  def temporalProgram:
    . == "test/staging/sm/Date/to-temporal-instant.js" or
    startswith("test/built-ins/Temporal/") or startswith("test/intl402/Temporal/") or startswith("test/built-ins/Date/prototype/toTemporalInstant/") or
    (startswith("test/intl402/") and (
    test("^test/intl402/DateTimeFormat/prototype/(formatToParts|formatRangeToParts)/temporal-objects-format-with-era[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(format|formatToParts|formatRange|formatRangeToParts)/temporal-objects-not-overlapping-options[.]js$") or
    . == "test/intl402/DateTimeFormat/constructor-options-calendar-future-fallback.js" or
    . == "test/intl402/DateTimeFormat/prototype/resolvedOptions/resolved-calendar-unicode-extensions-and-options.js" or
    test("^test/intl402/DateTimeFormat/prototype/format/temporal-plain(date|datetime|monthday|time|yearmonth)-formatting-datetime-style[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(format|formatToParts|formatRange|formatRangeToParts)/temporal-objects-resolved-time-zone[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/format/temporal-objects-format-weekday-long[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/formatToParts/dangi-calendar-dates[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(format|formatToParts|formatRange|formatRangeToParts)/compare-to-temporal[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(formatRange|formatRangeToParts)/(fails-on-distinct-temporal-types|to-datetime-formattable-with-different-arg-kinds)[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(formatRange|formatRangeToParts)/temporal-objects-throws-with-different-calendars[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-throws-typeerror-with-dissimilar-types[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(format|formatToParts|formatRange|formatRangeToParts)/temporal-zoneddatetime-not-supported[.]js$") or
    test("^test/intl402/DateTimeFormat/prototype/(format|formatToParts|formatRange|formatRangeToParts)/temporal-plain(date|datetime|time|monthday|yearmonth)-formatting-timezonename[.]js$") or
    test("^test/intl402/DurationFormat/prototype/(format|formatToParts)/(taint-temporal-duration-prototype|temporal-duration-(object|string)-arg)[.]js$")));
  .schema == "js-lean.test262/1" and .ok and .threads == 1
  and .lean == "4.37.1" and .node == "v25.2.1"
  and .summary.totals.files == 54112 and .summary.totals.variants == 103972
  and .summary.totals.proved >= 38508 and .summary.totals.provedVariants >= 74172
  and .summary.totals.proved == (.proofs | length)
  and ([.proofs[] | select(.path | startswith("test/language/expressions/new/"))] as $constructs
    | ($constructs | length) == 59 and ([$constructs[].path] | unique | length) == 59
    and ([$constructs[].modes | length] | add) == 118)
  and ([.proofs[] | select(.path | startswith("test/built-ins/Object/fromEntries/"))] as $entries
    | ($entries | length) == 25 and ([$entries[].path] | unique | length) == 25
    and ([$entries[].modes | length] | add) == 50)
  and ([.proofs[] | select(.path | startswith("test/language/expressions/object/"))] as $literals
    | ($literals | length) == 1186 and ([$literals[].path] | unique | length) == 1186
    and ([$literals[].modes | length] | add) == 2284)
  and .iteratorConcat.node == "v26.15.1" and .iteratorConcat == .summary.iteratorConcat
  and .iteratorConcat.files == ([.proofs[] | select(.path | startswith("test/built-ins/Iterator/concat/"))] | length)
  and .iteratorConcat.observations == 2 * .iteratorConcat.files
  and .shadowRealm.node == "v25.2.1" and .shadowRealm == .summary.shadowRealm
  and .shadowRealm.flag == "--harmony-shadow-realm"
  and .shadowRealm.files == ([.proofs[] | select(.profile | startswith("shadow"))] | length)
  and .shadowRealm.observations == ([.proofs[] | select(.profile | startswith("shadow")) | .modes | length] | add)
  and .immutable.node == "v26.15.1" and .immutable == .summary.immutable
  and .immutable.flag == "--js-immutable-arraybuffer"
  and .immutable.files == ([.proofs[] | select(.profile | startswith("typedImmutable"))] | length)
  and .immutable.observations == ([.proofs[] | select(.profile | startswith("typedImmutable")) | .modes | length] | add)
  and .collatorResolution == .summary.collatorResolution
  and .collatorResolution == {node:"v26.15.1",files:3,observations:6}
  and .collatorResolution.files == (.profiles.intlCollatorKeysCo.files + .profiles.intlCollatorKeys.files)
  and .collatorResolution.observations == (.profiles.intlCollatorKeysCo.variants + .profiles.intlCollatorKeys.variants)
  and .localeMinimize == .summary.localeMinimize
  and .localeMinimize == {node:"v26.15.1",files:1,observations:2}
  and ([.proofs[] | select(.profile == "intlLocaleLikely" and .modes == ["sloppy","strict"] and
    .path == "test/intl402/Locale/prototype/minimize/removing-likely-subtags-first-adds-likely-subtags.js")]|length) == 1
  and .casePlane == .summary.casePlane and .casePlane == {node:"v26.15.1",files:1,observations:2}
  and .casePlane.files == .profiles.stringCasePlane.files
  and .casePlane.observations == .profiles.stringCasePlane.variants
  and .emoji17 == .summary.emoji17 and .emoji17 == {node:"v26.15.1",files:5,observations:10}
  and .emoji17.files == .profiles.emojiSetsNew.files
  and .emoji17.observations == .profiles.emojiSetsNew.variants
  and .summary.regionData == {files:11,variants:22}
  and .summary.regionData.files == .profiles.intlRegion.files
  and .summary.regionData.variants == .profiles.intlRegion.variants
  and .summary.signPatterns == {files:41,variants:82}
  and .summary.signPatterns.files == (.profiles.intlSign.files + .profiles.intlSignParts.files)
  and .summary.signPatterns.variants == (.profiles.intlSign.variants + .profiles.intlSignParts.variants)
  and .summary.exponentData == {files:10,variants:20}
  and .summary.exponentData == (.profiles.intlExponent | {files,variants})
  and .summary.compactData == {files:10,variants:20}
  and .summary.compactData == (.profiles.intlCompact | {files,variants})
  and .summary.groupingData == {files:6,variants:12}
  and .summary.groupingData == (.profiles.intlGrouping | {files,variants})
  and .summary.testOptionsData == {files:4,variants:8}
  and .summary.testOptionsData == (.profiles.intlTestOptions | {files,variants})
  and .summary.prototypeTaintData == {files:9,variants:18}
  and .summary.prototypeTaintData == (.profiles.intlPrototypeTaint | {files,variants})
  and .summary.sanctionedFormatData == {files:1,variants:2}
  and .summary.sanctionedFormatData == (.profiles.intlSanctionedFormat | {files,variants})
  and .summary.currencyBaseData == {files:2,variants:4}
  and .summary.currencyBaseData == (.profiles.intlCurrencyBase | {files,variants})
  and .summary.generatorGc == {files:2,variants:3}
  and .summary.generatorGc == ([.profiles.smCapturedGc,.profiles.smIterationGc] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.dateMirrorData == {files:1,variants:2}
  and .summary.dateMirrorData == (.profiles.intlDateMirror | {files,variants})
  and .summary.dateStylePatternData == {files:3,variants:6}
  and .summary.dateStylePatternData == (.profiles.intlDateStylePattern | {files,variants})
  and .summary.arrayNumberStability == {files:2,variants:4}
  and .summary.arrayNumberStability == ([.profiles.intlArrayNumber,.profiles.intlArrayNumberTyped] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.bracedPower == {files:3,variants:6}
  and .summary.bracedPower == ([.profiles.stringBraced,.profiles.regExpBraced] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.pointBulkCapacity == {files:1,variants:2}
  and .summary.pointBulkCapacity == (.profiles.stringPointBulk | {files,variants})
  and .summary.guardedSpelling == {files:1,variants:2}
  and .summary.guardedSpelling == (.profiles.regExpGuarded | {files,variants})
  and .summary.legacyObjectDates == {files:2,variants:4}
  and .summary.legacyObjectDates == (.profiles.annexDateObject | {files,variants})
  and .summary.localeUnits == {files:2,variants:4}
  and .summary.localeUnits == (.profiles.stringLocaleUnits | {files,variants})
  and .summary.forcedIndexPowers == {files:1,variants:2}
  and .summary.forcedIndexPowers == (.profiles.regExpForcedIndex | {files,variants})
  and .summary.pastEndPowers == {files:1,variants:2}
  and .summary.pastEndPowers == (.profiles.regExpPastEnd | {files,variants})
  and .summary.negativeIndexPowers == {files:1,variants:2}
  and .summary.negativeIndexPowers == (.profiles.regExpNegativeIndex | {files,variants})
  and .summary.durationHourWidth == {files:1,variants:2}
  and .summary.durationHourWidth == (.profiles.intlDurationOpts | {files,variants})
  and .summary.durationFormatPatterns == {files:15,variants:30}
  and .summary.durationFormatPatterns == (.profiles.intlDurationPattern | {files,variants})
  and .summary.durationPatternParts == {files:15,variants:30}
  and .summary.durationPatternParts == (.profiles.intlDurationPatternParts | {files,variants})
  and .summary.durationClock == {files:3,variants:6}
  and .summary.durationClock == (.profiles.intlDurationClock | {files,variants})
  and .summary.durationZero == {files:1,variants:2}
  and .summary.durationZero == (.profiles.intlDurationZero | {files,variants})
  and .summary.durationTemporal == {files:6,variants:12}
  and .summary.durationTemporal.files == (.profiles.intlDurationTemporal.files + .profiles.intlDurationTemporalParts.files)
  and .summary.durationComponents == {files:4,variants:8}
  and .summary.durationComponents == (.profiles.intlDurationComponents | {files,variants})
  and .summary.dateTemporalEra == {files:2,variants:4}
  and .summary.dateTemporalEra == (.profiles.intlTemporalEra | {files,variants})
  and .summary.dateTemporalOverlap == {files:4,variants:8}
  and .summary.dateTemporalOverlap == (.profiles.intlTemporalOverlap | {files,variants})
  and .summary.dateTemporalStyle == {files:5,variants:10}
  and .summary.dateTemporalStyle == (.profiles.intlTemporalStyle | {files,variants})
  and .summary.dateTemporalZone == {files:4,variants:8}
  and (.profiles.intlTemporalZone | {files,variants}) == {files:2,variants:4}
  and (.profiles.intlTemporalZoneParts | {files,variants}) == {files:2,variants:4}
  and .summary.dateTemporalLongDay == {files:1,variants:2}
  and .summary.dateTemporalLongDay == (.profiles.intlTemporalLongDay | {files,variants})
  and .summary.lunarDangiYear == {files:1,variants:2}
  and .summary.lunarDangiYear == (.profiles.intlLunarFieldsTemporal | {files,variants})
  and .summary.dateLunarCompare == {files:1,variants:2}
  and .summary.dateLunarCompare == (.profiles.intlLunarCompare | {files,variants})
  and .summary.dateKind == {files:4,variants:8}
  and .summary.dateKind.files == .profiles.intlDateKind.files
  and .summary.dateZoned == {files:4,variants:8}
  and .summary.dateZoned.files == .profiles.intlDateZoned.files
  and .summary.dateCalendar == {files:3,variants:6}
  and .summary.dateCalendar == (.profiles.intlDateCalendar | {files,variants})
  and .summary.datePlain == {files:20,variants:40}
  and .summary.datePlain.files == (.profiles.intlDatePlainParts.files + .profiles.intlDatePlainText.files)
  and .summary.dateEdge == {files:4,variants:8}
  and .summary.dateEdge == (.profiles.intlDateEdge | {files,variants})
  and .summary.dateString == {files:4,variants:8}
  and .summary.dateString == (.profiles.intlDateString | {files,variants})
  and .summary.dateFraction == {files:4,variants:8}
  and .summary.dateFraction == (.profiles.intlDateFraction | {files,variants})
  and .summary.dateCollapse == {files:2,variants:4}
  and .summary.dateCollapse == (.profiles.intlDateCollapse | {files,variants})
  and .summary.dateUpdate == {files:2,variants:4}
  and .summary.dateUpdate == (.profiles.intlDateUpdate | {files,variants})
  and .summary.mathRange == {files:3,variants:6}
  and .summary.mathRange == (.profiles.intlMathRange | {files,variants})
  and .summary.mathNaN == {files:1,variants:2}
  and .summary.mathNaN == (.profiles.intlMathSingleNaN | {files,variants})
  and .summary.intrinsicOptions == {files:4,variants:8}
  and .summary.intrinsicOptions == (.profiles.intlIntrinsicPrototype | {files,variants})
  and .summary.compareData == {files:3,variants:6}
  and .summary.compareData == (.profiles.intlCompare | {files,variants})
  and .summary.segmentWalkData == {files:3,variants:6}
  and .summary.segmentWalkData == (.profiles.intlSegmentWalk | {files,variants})
  and .summary.segmentEdgeData == {files:2,variants:4}
  and .summary.segmentEdgeData == (.profiles.intlSegmentEdge | {files,variants})
  and .summary.segmentOffsetData == {files:1,variants:2}
  and .summary.segmentOffsetData == (.profiles.intlSegmentOffsetOne | {files,variants})
  and .summary.segmentStringData == {files:1,variants:2}
  and .summary.segmentStringData == (.profiles.intlSegmentString | {files,variants})
  and .summary.pluralFrench == {files:1,variants:2}
  and .summary.pluralFrench == (.profiles.intlPluralFrench | {files,variants})
  and .summary.pluralData == {files:2,variants:4}
  and .summary.pluralData == {files:(.profiles.intlPluralData.files + .profiles.intlPluralDataRange.files),
    variants:(.profiles.intlPluralData.variants + .profiles.intlPluralDataRange.variants)}
  and .summary.localeDirection == {files:2,variants:4}
  and .summary.localeDirection == (.profiles.intlLocaleDirection | {files,variants})
  and .summary.localeLookup == {files:5,variants:10}
  and .summary.localeLookup == (.profiles.intlLocaleLookup | {files,variants})
  and .summary.localeLikely == {files:3,variants:6}
  and .summary.localeLikely == (.profiles.intlLocaleLikely | {files,variants})
  and .summary.localeLegacy == {files:1,variants:2}
  and .summary.localeLegacy == (.profiles.intlLocaleLegacy | {files,variants})
  and .summary.collatorKeys == {files:6,variants:12}
  and .summary.collatorKeys == ([.profiles.intlCollatorKeys,.profiles.intlCollatorKeysCo,.profiles.intlCollatorKeysTag,.profiles.intlCollatorKeysUsage] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.legacyMatchReads == {files:3,variants:6}
  and .summary.legacyMatchReads == (.profiles.intlLegacyMatch | {files,variants})
  and .summary.collatorSorts == {files:2,variants:4}
  and .summary.collatorSorts == ([.profiles.intlCollatorSort,.profiles.intlCollatorSortLocale] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.collatorEqual == {files:1,variants:2}
  and .summary.collatorEqual == (.profiles.intlCollatorEqual | {files,variants})
  and .summary.collatorPunct == {files:3,variants:6}
  and .summary.collatorPunct == ([.profiles.intlCollatorPunct,.profiles.intlCollatorPunctDefaults,.profiles.intlCollatorPunctScale] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.collatorData == {files:3,variants:6}
  and .summary.collatorData == ([.profiles.intlCollatorData,.profiles.intlCollatorDataPhone,.profiles.intlCollatorDataUsage] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.collatorFilter == {files:1,variants:2}
  and .summary.collatorFilter == (.profiles.intlCollatorFilter | {files,variants})
  and .summary.collatorRequested == {files:2,variants:4}
  and .summary.collatorRequested == ([.profiles.intlCollatorRequested,.profiles.intlCollatorRequestedOptions] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.collatorIgnored == {files:1,variants:2}
  and .summary.collatorIgnored == (.profiles.intlCollatorIgnored | {files,variants})
  and .summary.collatorResolved == {files:1,variants:2}
  and .summary.collatorResolved == (.profiles.intlCollatorResolved | {files,variants})
  and .summary.localeCasing == {files:6,variants:12}
  and .summary.localeCasing == (.profiles.intlCase | {files,variants})
  and .summary.localeCaseDotted == {files:1,variants:2}
  and .summary.localeCaseDotted == (.profiles.intlCaseDotted | {files,variants})
  and .summary.numberFormatAgreement == {files:3,variants:6}
  and .summary.numberFormatAgreement == ([.profiles.intlFormatBig,.profiles.intlFormatMap,.profiles.intlFormatBound] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.bigDecimalAgreement == {files:2,variants:4}
  and .summary.bigDecimalAgreement == (.profiles.intlBigDecimal | {files,variants})
  and .summary.numberStyleDigits == {files:2,variants:4}
  and .summary.numberStyleDigits == (.profiles.intlStyleDigits | {files,variants})
  and .summary.roundingModeErrors == {files:1,variants:2}
  and .summary.roundingModeErrors == (.profiles.intlModeAbrupt | {files,variants})
  and .summary.dateSystems == {files:2,variants:4}
  and .summary.dateSystems == ([.profiles.intlDateSystems,.profiles.intlDateSystemsCasing] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.systemChoice == {files:2,variants:4}
  and .summary.systemChoice == ([.profiles.intlSystemChoice,.profiles.intlSystemChoiceIncludes] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.systemDigits == {files:1,variants:2}
  and .summary.systemDigits == (.profiles.intlSystemDigits | {files,variants})
  and .summary.roundInput == {files:3,variants:6}
  and .summary.roundInput == (.profiles.intlRoundInput | {files,variants})
  and .summary.roundMatrix == {files:1,variants:2}
  and .summary.roundMatrix == (.profiles.intlRoundMatrix | {files,variants})
  and .summary.plainNumberFormatting == {files:3,variants:6}
  and .summary.plainNumberFormatting == (.profiles.intlPlainNumber | {files,variants})
  and .summary.plainSpecialFormatting == {files:2,variants:4}
  and .summary.plainSpecialFormatting == (.profiles.intlPlainSpecial | {files,variants})
  and .summary.speedFormatting == {files:7,variants:14}
  and .summary.speedFormatting == ([.profiles.intlSpeed,.profiles.intlSpeedParts,.profiles.intlSpeedMeter] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.speedSpacing == {files:4,variants:8}
  and .summary.speedSpacing == ([.profiles.intlSpeedSpacing,.profiles.intlSpeedSpacingParts] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.inertExtensionKeys == {files:2,variants:4}
  and .summary.inertExtensionKeys == ([.profiles.intlInertKeys,.profiles.intlInertKeysDate] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.precisionPartFields == {files:2,variants:4}
  and .summary.precisionPartFields == ([.profiles.intlPrecisionParts,.profiles.intlPrecisionPartsDeep] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.numberSpanSources == {files:3,variants:6}
  and .summary.numberSpanSources == ([.profiles.intlNumberSpan,.profiles.intlNumberSpanParts] | {files:map(.files)|add,variants:map(.variants)|add})
  and .summary.rebuildNumberParts == {files:1,variants:2}
  and .summary.rebuildNumberParts == (.profiles.intlNumberRebuild | {files,variants})
  and .summary.numberResolvedFields == {files:1,variants:2}
  and .summary.numberResolvedFields == (.profiles.intlNumberResolved | {files,variants})
  and .summary.relativeResultFields == {files:1,variants:2}
  and .summary.relativeResultFields == (.profiles.intlRelativeResult | {files,variants})
  and .summary.dateDayPeriod == {files:6,variants:12}
  and .summary.dateDayPeriod == (.profiles.intlDayPeriod | {files,variants})
  and .summary.dateSubsecond == {files:2,variants:4}
  and .summary.dateSubsecond == (.profiles.intlSubsecond | {files,variants})
  and .summary.dateSubsecondRange == {files:2,variants:4}
  and .summary.dateSubsecondRange == (.profiles.intlSubsecondRange | {files,variants})
  and .summary.durationDigital == {files:4,variants:8}
  and .summary.durationDigital == (.profiles.intlDurationDigital | {files,variants})
  and .summary.numeralData == {files:6,variants:12}
  and .summary.numeralData.files == .profiles.intlNumeral.files
  and .summary.numeralData.variants == .profiles.intlNumeral.variants
  and .summary.catalogData == {files:16,variants:32}
  and .summary.catalogData.files == (.profiles.intlCatalogEntry.files + .profiles.intlCatalogEntryHelper.files
    + .profiles.intlCatalogShape.files + .profiles.intlCatalogShapeHelper.files
    + .profiles.intlCatalogDisplayHelper.files)
  and .summary.catalogData.variants == (.profiles.intlCatalogEntry.variants + .profiles.intlCatalogEntryHelper.variants
    + .profiles.intlCatalogShape.variants + .profiles.intlCatalogShapeHelper.variants
    + .profiles.intlCatalogDisplayHelper.variants)
  and .summary.aliasData == {files:3,variants:6}
  and .summary.aliasData.files == (.profiles.intlTagAliasRegion.files + .profiles.intlTagAliasZone.files)
  and .summary.transformGrammar == {files:2,variants:4}
  and .summary.transformGrammar == (.profiles.intlTransformRFC | {files,variants})
  and .summary.languageData == {files:5,variants:10}
  and .summary.languageData.files == .profiles.intlTagBase.files
  and .summary.preferenceSupport == {files:3,variants:6}
  and .profiles.intlPreferenceFeature.files == .summary.preferenceSupport.files
  and .summary.constructorLocaleData == {files:4,variants:8}
  and .profiles.intlConstructorLocales.files == .summary.constructorLocaleData.files
  and .summary.subclassData == {files:7,variants:14}
  and ([.proofs[] | select((.profile == "intlSubclass" or .profile == "intlSubclassCompare" or .profile == "intlSubclassMethod")
    and .path != "test/intl402/Locale/subclassing.js")] | length) == .summary.subclassData.files
  and .summary.boxStability == {files:2,variants:4}
  and ([.proofs[] | select(.profile == "intlOptionBox" and (.path | endswith("/constructor-options-toobject.js")))] | length) == .summary.boxStability.files
  and .summary.yearData == {files:1,variants:2}
  and .summary.yearData.files == .profiles.intlEmptyOptionsYear.files
  and .summary.yearData.variants == .profiles.intlEmptyOptionsYear.variants
  and .summary.snapshotData == {files:3,variants:6}
  and .summary.snapshotData.files == .profiles.intlSnapshotProperty.files
  and .summary.snapshotData.variants == .profiles.intlSnapshotProperty.variants
  and .summary.recordData == {files:2,variants:4}
  and .summary.recordData.files == .profiles.intlProbeRecordData.files
  and .summary.recordData.variants == .profiles.intlProbeRecordData.variants
  and .summary.localeNonempty == {files:2,variants:4}
  and .summary.localeNonempty.files == .profiles.intlLocaleInfoData.files
  and .summary.localeNonempty.variants == .profiles.intlLocaleInfoData.variants
  and .summary.listPatterns == {files:16,variants:32}
  and .summary.listPatterns.files == .profiles.intlListRender.files
  and .summary.listPatterns.variants == .profiles.intlListRender.variants
  and .summary.decimalRounding == {files:30,variants:60}
  and .summary.decimalRounding.files == .profiles.intlDecimalRound.files
  and .summary.decimalRounding.variants == .profiles.intlDecimalRound.variants
  and .summary.localeAvailability == {files:15,variants:30}
  and .summary.localeAvailability.files == (.profiles.intlAvailable.files + .profiles.intlAvailableHelper.files +
    .profiles.intlSupportedShape.files + .profiles.intlSupportedSpecific.files)
  and .summary.localeAvailability.variants == (.profiles.intlAvailable.variants + .profiles.intlAvailableHelper.variants +
    .profiles.intlSupportedShape.variants + .profiles.intlSupportedSpecific.variants)
  and .numberingSystems == .summary.numberingSystems
  and .numberingSystems == {node:"v26.15.1",files:11,observations:22}
  and .intlPlural == .summary.intlPlural and .intlPlural == {node:"v26.15.1",files:8,observations:16}
  and ([.proofs[] | select(.profile == "intlPluralNotation" and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/intl402/PluralRules/compactDisplay-undefined-unless-notation-compact.js","test/intl402/PluralRules/notation.js"]
  and ([.proofs[] | select(.profile == "intlPluralProperties" and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/intl402/PluralRules/prototype/resolvedOptions/properties.js"]
  and ([.proofs[] | select(.profile == "intlPluralFrench" and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/intl402/PluralRules/prototype/select/notation.js"]
  and ([.proofs[] | select(.profile == "intlEmptyOptionsPlural" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/PluralRules/default-options-object-prototype.js","0d8dbc7f575afcee750281c78dac24a78c82042667e80a883c5fdede3b60737d"]])
  and ([.proofs[] | select(.profile == "intlResultOrderNotation" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/PluralRules/prototype/resolvedOptions/order.js","4a1fdc7882dc039108fdf5c45ed8bed9ab0b78cf5ac58c56b91dd4b29ac1ca58"]])
  and ([.proofs[] | select(.profile == "intlOrderObserverPlural" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/PluralRules/constructor-option-read-order.js","6f1c95fa4c37270f9033b0ecd55b6ebdf7b051f137143a75b4b62b31e53e5721"]])
  and ([.proofs[] | select(.profile == "intlOptionsPlural" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/PluralRules/constructor-options-throwing-getters.js","a9c11b9c637581868c2cf4ac978c323942f15ad1ef3f8248f1bdd7273bd18644"]])
  and .upsert.node == "v26.15.1" and .upsert == .summary.upsert
  and .upsert.files == ([.proofs[] | select(.path | test("^test/built-ins/(Weak)?Map/prototype/getOrInsert(Computed)?/"))] | length)
  and .upsert.observations == ([.proofs[] | select(.path | test("^test/built-ins/(Weak)?Map/prototype/getOrInsert(Computed)?/")) | .modes | length] | add)
  and .temporal.node == "v26.15.1"
  and .temporal.files == ([.proofs[] | select(.path | temporalProgram)] | length)
  and all(.proofs[];
    (.profile | temporalGroup) ==
    (.path | temporalProgram))
  and .temporal.files == ([.profiles | to_entries[] | select(.key | temporalGroup) | .value.files] | add)
  and .temporal.observations == 2 * .temporal.files
  and .summary.totals.provedVariants == .observations
  and .summary.totals.provedVariants == ([.proofs[].modes | length] | add)
  and ([.proofs[].path] | unique | length) == (.proofs | length)
  and (.audit | length) >= 17438
  and (.moduleBuilds | length) == .workers
  and ((.modules | length) as $moduleCount | all(.moduleBuilds[]; . > 0 and . <= $moduleCount))
  and .workers >= 1 and (.workerMs | length) == .workers
  and .jobs >= 1 and .jobs <= 4 and .jobs == ((env.TEST262_EXPECT_JOBS // (.jobs | tostring)) | tonumber)
  and .summary.divergences.files == 722 and .summary.divergences.variants == 1179
  and (([.differences.proofs[] | select(.profile == "classLabels") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/language/statements/class/elements/arrow-body-arguments-label.js","653485e28d375223d109ed09b382f289d07ee4b55ae8176dcc3edaf4d0e831d4"],["test/language/statements/class/static-init-arguments-label.js","d91ea102c6a3f3b53bb13a5b3a2c4ad8d802a3dbb3ad160cd6481a635f3530ee"]])
  and ([.differences.proofs[] | select(.profile == "intlFallbackRealm") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]]) ==
    [["test/intl402/FallbackSymbol/per-realm.js","2d62190c82c9daf3b6b13de507afad0d661e23cbf044f25bedac38eaf9e505da"]]
  and ([.differences.proofs[] | select(.profile == "temporalISOResolution") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/built-ins/Temporal/PlainDateTime/from/calendarresolvefields-error-ordering.js","151eb34e1ea5e305ab7d4517fd79a6dc5bf0175d20afa6fb3bd011c4690008b8"],
     ["test/built-ins/Temporal/PlainYearMonth/from/calendarresolvefields-error-ordering.js","cf84201ad0f88da4488d0294e13acf8d720cd6c7b7595c69de87ba34db9cf2e6"],
     ["test/built-ins/Temporal/ZonedDateTime/from/calendarresolvefields-error-ordering.js","961acea90953f254226c4c7cff23e4ab57b29ccd6d2abbd8f4a1400ba7bd5589"]]
  and ([.differences.proofs[] | select(.profile == "functionClassThrowRealm") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/built-ins/Function/internals/Construct/derived-this-uninitialized-realm.js","297dc701fdcb604fba0f218863528f7ea7ecbf04fbbf7e90cf9ed8d5d52de1d8"]]
  and ([.differences.proofs[] | select(.profile == "temporalEraValidation") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/intl402/Temporal/PlainDate/from/calendar-invalid-era-empty-string.js","24b0b9333ec7f543cd013bc1faf52dea5851d0a4dd4491a9f8d5c790c57ca85b"],
     ["test/intl402/Temporal/PlainDateTime/from/calendar-invalid-era-empty-string.js","98397eac65d3540f9526686e8a96779e6aefd319504e4b6dca788fb0dca8647c"],
     ["test/intl402/Temporal/PlainMonthDay/from/calendar-invalid-era-empty-string.js","a9fec2c952208e6ded6cbc69992af4a66d8cc7682beaf0d249f365afecc1f74e"],
     ["test/intl402/Temporal/PlainYearMonth/from/calendar-invalid-era-empty-string.js","0d98d54e48894d98b86969e8e31980b8dfe7162724f18a68566d5190fb52f9ec"],
     ["test/intl402/Temporal/ZonedDateTime/from/calendar-invalid-era-empty-string.js","b7e669024d085d6f236f79254fa396a3944cbd3429c3223f3eb8bf98ea490f07"]]
  and ([.differences.proofs[] | select(.profile == "temporalCalendarFallback") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/intl402/Temporal/PlainDate/from/islamic.js","963e01addf59301fb805eecc3c23608f9b460bf9bb8908fa36db9e99835efaa6"],
     ["test/intl402/Temporal/PlainDateTime/from/islamic.js","57f0857eb36ab5e20579679d59c1b65cf9795aed1c1bf7543f7d749e78327306"],
     ["test/intl402/Temporal/PlainMonthDay/from/islamic.js","97567e02b48647eabb4345827c5569558b9d4c9cc6fba62dcb9da09782d67007"],
     ["test/intl402/Temporal/PlainYearMonth/from/islamic.js","3bea8ece2d4d01d7dd2c3b79046a4c0239179a9427241856ee657d53912d48e2"],
     ["test/intl402/Temporal/ZonedDateTime/from/islamic.js","378390b97021a13eba315e91f28e684a90ec956a7e4a65157ea8a337be4d1a27"]]
  and ([.differences.proofs[] | select(.profile == "temporalRejectText") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]]) ==
    [["test/built-ins/Temporal/Duration/from/argument-string-invalid.js","cb4615d0d4a46eb34526d3e6941123a7e61c0812710cc5ec0e8b0c4ac79c97ac"]]
  and ([.differences.proofs[] | select(.profile == "temporalRejectStrings") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/built-ins/Temporal/Instant/from/argument-string-invalid.js","f818454794add2da727515d9d4ea01b2716f369c558d0d7afc7d169802999eaf"],
     ["test/built-ins/Temporal/PlainDate/from/argument-string-invalid.js","b07bbc950cd54aee11f8604e79fde9f70aa40301f74bef3404fdcdb2b1b3352d"],
     ["test/built-ins/Temporal/PlainDateTime/from/argument-string-invalid.js","c3d45df1e97615d325fc051a9684d973f5244f572968b71336cd8bfcfbda361e"],
     ["test/built-ins/Temporal/PlainTime/from/argument-string-invalid.js","67a765d0ab201d7b7a62d2a5b21d6c9bf7b59ca8dcccd7a22e32eca0373b611d"]]
  and ([.differences.proofs[] | select(.profile == "temporalRejectHelper") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/built-ins/Temporal/PlainMonthDay/prototype/equals/argument-string-invalid.js","6ccb5e8ea72d431ecaf4cc6cc55205e56c204ab312b7792619623cf60ba23d7a"],
     ["test/built-ins/Temporal/PlainYearMonth/compare/argument-string-invalid.js","76e53975c64a0e3e25adfc8c42d26fc9081e0a07424a9a475ec2a1953e0f67a4"],
     ["test/built-ins/Temporal/PlainYearMonth/from/argument-string-invalid.js","853980a6d15baeee60789ad94d53ff3454a1bc37332e3e745bcecf0e1a49bb23"],
     ["test/built-ins/Temporal/PlainYearMonth/prototype/equals/argument-string-invalid.js","dd4b552c0d78bbcd6fb135aa9c83afc85f2ff214ab37279665a7c3b416c30133"],
     ["test/built-ins/Temporal/PlainYearMonth/prototype/since/argument-string-invalid.js","9a19639d618a43d48ccc6a3248a8cd8923d5174e31027e82e7566e49e4ba0de1"],
     ["test/built-ins/Temporal/PlainYearMonth/prototype/until/argument-string-invalid.js","879074353189472e0b6e8f44449c45ef9c4ce24b3dc86234f4e04cc52c80d86b"]]
  and (([.differences.proofs[] | select(.profile == "globalBridge") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] | sort) ==
    [["test/language/global-code/script-decl-func-err-non-configurable.js","205b0ad0f244c474a6804570e3e5dae00899bb5f2352ce3e7e162341e89cc8be"],["test/language/global-code/script-decl-var-collision.js","7d4c31f6fb7f804323bae8a2f5fce25e1193a5bd1c5a7c815fea322cec1f2e8a"]])
  and ([.differences.proofs[] | select(.profile == "shadowGlobalsOrdinary" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/built-ins/ShadowRealm/prototype/evaluate/globalthis-ordinary-object.js","b13c31d0a5784b1fed20118aef744d26e127582e4b30a882fae69a6e0e9cf9a5"]])
  and ([.differences.proofs[] | select(.profile == "shadowExport" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/built-ins/ShadowRealm/prototype/importValue/throws-if-exportname-not-string.js","a5273544caea62281588331df3fed48d9be4102fae386b4f1b24c6eb9b83b92e"]])
  and ([.differences.proofs[] | select(.profile == "stackAccessFailure") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-proxy-trap-rejects.js","test/built-ins/Error/prototype/stack/setter-proxy-trap-throws.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessAround") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-proxy-wrapping-prototype.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessPair") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-receiver-is-proxy.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessTable") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-creates-own-property.js","test/built-ins/Error/prototype/stack/setter-receiver-is-other-prototype.js"]
  and ([.differences.proofs[] | select(.profile == "usingConstantAsync") | [.path,.sha256]] ==
    [["test/language/statements/await-using/syntax/await-using-invalid-assignment-statement-body-for-of.js","5a9e595a0efaf3836c193e72fd81c3b7ac254b3b91a58d794870b37d0461b8cf"]])
  and ([.differences.proofs[] | select(.profile == "stackAccessBorrow") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-cross-realm.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessDelete") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-delete-round-trip.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessAssign") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-via-assignment.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessData") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-empty-string.js","test/built-ins/Error/prototype/stack/setter-existing-own-property.js","test/built-ins/Error/prototype/stack/setter-non-writable-stack.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessOther") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-non-error-receiver.js","test/built-ins/Error/prototype/stack/setter-receiver-is-null-proto.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessGuard") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-no-argument.js","test/built-ins/Error/prototype/stack/setter-non-extensible-receiver.js","test/built-ins/Error/prototype/stack/setter-non-string-value.js","test/built-ins/Error/prototype/stack/setter-own-accessor.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessForeign") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/getter-cross-realm.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessPlain") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/getter-no-error-data.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessProxy") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/getter-receiver-is-proxy.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessNative") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/getter-data-property-shadows.js","test/built-ins/Error/prototype/stack/getter-error-as-prototype.js","test/built-ins/Error/prototype/stack/getter-error-instance.js","test/built-ins/Error/prototype/stack/getter-error-prototype.js","test/built-ins/Error/prototype/stack/getter-foreign-new-target.js","test/built-ins/Error/prototype/stack/getter-subclass.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessOwn") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/instance-no-own-stack.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessNames") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/instance-not-enumerable.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessProperty") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/prop-desc.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessGet") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/getter-this-not-object.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessGetCtor") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/getter-not-a-constructor.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessSet") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-receiver-is-prototype.js","test/built-ins/Error/prototype/stack/setter-this-not-object.js"]
  and ([.differences.proofs[] | select(.profile == "stackAccessSetCtor") | .path] | sort) ==
    ["test/built-ins/Error/prototype/stack/setter-not-a-constructor.js"]
  and ([.differences.proofs[] | select(.profile == "mathSumClose") | .path] | sort) ==
    ["test/built-ins/Math/sumPrecise/throws-on-non-number.js"]
  and ([.differences.proofs[] | select(.profile == "mathSumIterator") | .path] | sort) ==
    ["test/built-ins/Math/sumPrecise/takes-iterable.js"]
  and ([.differences.proofs[] | select(.profile == "mathSum") | .path] | sort) ==
    ["test/built-ins/Math/sumPrecise/sum-is-NaN.js",
     "test/built-ins/Math/sumPrecise/sum-is-infinite.js",
     "test/built-ins/Math/sumPrecise/sum-is-minus-zero.js",
     "test/built-ins/Math/sumPrecise/sum.js"]
  and ([.differences.proofs[] | select(.profile == "temporalTimeDesignatorHelper") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]] ==
    [["test/built-ins/Temporal/PlainDate/prototype/toPlainDateTime/argument-string-time-designator-required-for-disambiguation.js","5834fbf6a90d858617ee7c64c30aef43936a6afb4377df465d2efcaea9ff5d21"],
     ["test/built-ins/Temporal/PlainDate/prototype/toZonedDateTime/argument-string-time-designator-required-for-disambiguation.js","090db06df9e9cc0bb52350e629812cdff9d70f7efb3bc8e9ab01284c3eb3ff76"],
     ["test/built-ins/Temporal/PlainDateTime/prototype/withPlainTime/argument-string-time-designator-required-for-disambiguation.js","8c9ec0697a3d6b4fe21e11279c23119cc0e2fbca1490c1569484dad0f2a21809"],
     ["test/built-ins/Temporal/PlainTime/compare/argument-string-time-designator-required-for-disambiguation.js","3761a876a6c4704e6457a1d2297f938c0cbb56b7e0037f0790181f65d597dadd"],
     ["test/built-ins/Temporal/PlainTime/from/argument-string-time-designator-required-for-disambiguation.js","adf9f823d55f58ada6b37e547a402adcc79ece7c3148bb808d7bdaf0c12e3060"],
     ["test/built-ins/Temporal/PlainTime/prototype/equals/argument-string-time-designator-required-for-disambiguation.js","3118ead40ba867f87ee32a878f2da2cd79af2552feaf5ed3c424b22e82559024"],
     ["test/built-ins/Temporal/PlainTime/prototype/since/argument-string-time-designator-required-for-disambiguation.js","e0b2c5f192133c0fb0853c902114a1b389bbc4fb1166b9f0b3c1e6e45c856653"],
     ["test/built-ins/Temporal/PlainTime/prototype/until/argument-string-time-designator-required-for-disambiguation.js","b16daa79c9823403a57b89626b866b1d24941d972f3b98341728653267332d05"],
     ["test/built-ins/Temporal/ZonedDateTime/prototype/withPlainTime/argument-string-time-designator-required-for-disambiguation.js","bfa3e1b75a9a4e05413ffccc3f43a85ef0a55c95ad794091d4e38115197bd1ad"]])
  and ([.differences.proofs[] | select(.profile == "temporalDurationLimit") | [.path,.sha256]] ==
    [["test/built-ins/Temporal/Duration/from/argument-duration-out-of-range.js",
      "2b10590738cfa4862ae8bae10ab7efdd7a160a797d0a87c5f2802661e5463f96"]])
  and ([.differences.proofs[] | select(.profile == "asyncDisposeReturn") | [.path,.sha256]] ==
    [["test/built-ins/AsyncIteratorPrototype/Symbol.asyncDispose/invokes-return.js",
      "e377810769a55f19f5629c0f641bf7b145936a32460eadd76807ac1c58619bfb"]])
  and ([.differences.proofs[] | select(.profile == "syncEvalParams")] | length) == 56
  and .profiles.syncEvalParams.files >= 40 and .profiles.syncEvalParams.files == .profiles.syncEvalParams.variants
  and .profiles.symbolRealm.files >= 13 and .profiles.symbolRealm.variants == 2 * .profiles.symbolRealm.files
  and .profiles.symbolRegistry.files >= 9 and .profiles.symbolRegistry.variants == 2 * .profiles.symbolRegistry.files
  and .profiles.symbolRegistryRealm.files >= 2 and .profiles.symbolRegistryRealm.variants == 2 * .profiles.symbolRegistryRealm.files
  and ([.differences.proofs[] | select(.profile == "asyncEvalParams")] | length) == 32
  and ([.differences.proofs[] | select(.profile == "generatorEvalParams")] | length) == 32
  and .profiles.asyncEvalParams.files >= 16 and .profiles.asyncEvalParams.files == .profiles.asyncEvalParams.variants
  and .profiles.generatorEvalParams.files >= 16 and .profiles.generatorEvalParams.files == .profiles.generatorEvalParams.variants
  and ([.differences.proofs[] | select(.profile == "proxyWith")] | length) == 3
  and ([.differences.proofs[] | select(.profile == "proxyWithLog")] | length) == 4
  and all(.proofs[], .differences.proofs[];
    if (.profile | startswith("proxyWith")) then .modes == ["sloppy"] else true end)
  and ([.differences.proofs[] | select(.profile == "throwType")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "throwTypeHelper")] | length) == 2
  and .summary.unobserved.files == 203 and .summary.unobserved.variants == 406
  and ([.kernelOnly.proofs[] | select(.profile == "intlLocaleVariants" and .modes == ["sloppy","strict"]) | [.path,.sha256]] | sort) ==
    [
      ["test/intl402/Locale/constructor-options-variants-valid.js","3f636ca71f4f6a75e8f818b341707ac17ead7ba0e432c3a12877e3dd1cbdaf07"],
      ["test/intl402/Locale/getters-grandfathered.js","ceeed7dae8982cff3e72b1e7dd4a1418f9d2bcea232db883eaf6364a73b7845a"],
      ["test/intl402/Locale/getters-missing.js","c2240161788e4a0deffadaff24efc3c43cc031703b4999c9779d5270061ba5e3"]
    ]
  and ([.kernelOnly.proofs[] | select(.profile == "intlLocaleVariantsFull" and .modes == ["sloppy","strict"]) | [.path,.sha256]] | sort) ==
    [
      ["test/intl402/Locale/getters.js","8e0b947b19c9ba9b376341462d97391acd7d570dd7143c4c9fcb9b2a2646a615"]
    ]
  and ([.kernelOnly.proofs[] | select(.profile == "intlLocaleGetterOrder" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/Locale/constructor-getter-order.js","ee7935bd44614b4c2095766bfc328b02c28264e04ac036bc6d93223db32b8044"]])
  and ([.kernelOnly.proofs[] | select(.profile == "intlLocaleRangeVariants" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/Locale/constructor-options-variants-invalid.js","b2c1b4589959a1c94ab97ab3049489289a649ef9324e021541250063654a991f"]])
  and ([.kernelOnly.proofs[] | select(.profile == "intlOptionsLocale" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/intl402/Locale/constructor-options-throwing-getters.js","c2b93ea685d76e9d43a1dc4339b298323d1cf8809e1ddf66e2b9e20d07eab882"]])
  and ([.kernelOnly.proofs[] | select(.profile == "shadowGlobalsConfig" and .modes == ["sloppy","strict"]) | [.path,.sha256]] ==
    [["test/built-ins/ShadowRealm/prototype/evaluate/globalthis-config-only-properties.js","5f4f5c48f98d7d21d33d19de64f450f5eacda6fd43c9b896aa8671c2e0c16051"]])
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryProperties"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/result-property-descriptors.js","test/built-ins/Promise/allSettledKeyed/result-property-descriptors.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryRecords"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/arg-is-function.js","test/built-ins/Promise/allKeyed/getownproperty-not-enumerable.js","test/built-ins/Promise/allKeyed/getownproperty-returns-undefined.js","test/built-ins/Promise/allKeyed/non-enumerable-properties-only.js","test/built-ins/Promise/allKeyed/symbol-keys.js","test/built-ins/Promise/allSettledKeyed/arg-is-function.js","test/built-ins/Promise/allSettledKeyed/getownproperty-not-enumerable.js","test/built-ins/Promise/allSettledKeyed/getownproperty-returns-undefined.js","test/built-ins/Promise/allSettledKeyed/non-enumerable-properties-only.js","test/built-ins/Promise/allSettledKeyed/symbol-keys.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryRecordsArray"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/get-value-not-called-for-non-enumerable.js","test/built-ins/Promise/allKeyed/non-enumerable-properties-ignored.js","test/built-ins/Promise/allKeyed/prototype-keys-ignored.js","test/built-ins/Promise/allKeyed/resolves-empty-object.js","test/built-ins/Promise/allSettledKeyed/get-value-not-called-for-non-enumerable.js","test/built-ins/Promise/allSettledKeyed/non-enumerable-properties-ignored.js","test/built-ins/Promise/allSettledKeyed/prototype-keys-ignored.js","test/built-ins/Promise/allSettledKeyed/resolved-all-fulfilled.js","test/built-ins/Promise/allSettledKeyed/resolved-all-mixed.js","test/built-ins/Promise/allSettledKeyed/resolved-all-rejected.js","test/built-ins/Promise/allSettledKeyed/resolves-empty-object.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryPending"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/reject-deferred.js","test/built-ins/Promise/allKeyed/reject-first.js","test/built-ins/Promise/allKeyed/reject-immed.js","test/built-ins/Promise/allKeyed/reject-last.js","test/built-ins/Promise/allKeyed/reject-second.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryPendingArray"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/key-order-preserved.js","test/built-ins/Promise/allSettledKeyed/key-order-preserved.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryResolver"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/invoke-resolve-get-once.js","test/built-ins/Promise/allKeyed/invoke-resolve-return.js","test/built-ins/Promise/allSettledKeyed/invoke-resolve-get-once.js","test/built-ins/Promise/allSettledKeyed/invoke-resolve-return.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryCallbacks"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/invoke-resolve-custom.js","test/built-ins/Promise/allKeyed/resolve-before-loop-exit.js","test/built-ins/Promise/allKeyed/resolve-from-same-thenable.js","test/built-ins/Promise/allSettledKeyed/invoke-resolve-custom.js","test/built-ins/Promise/allSettledKeyed/reject-from-same-thenable.js","test/built-ins/Promise/allSettledKeyed/resolve-before-loop-exit.js","test/built-ins/Promise/allSettledKeyed/resolve-from-same-thenable.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryElements"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/resolve-element-function-properties.js","test/built-ins/Promise/allSettledKeyed/element-function-properties.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryTypes"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/arg-not-object-reject-bigint.js","test/built-ins/Promise/allKeyed/arg-not-object-reject.js","test/built-ins/Promise/allKeyed/invoke-then-not-callable-reject.js","test/built-ins/Promise/allKeyed/resolve-missing-reject-with-typeerror.js","test/built-ins/Promise/allKeyed/resolve-not-callable-reject-with-typeerror.js","test/built-ins/Promise/allSettledKeyed/arg-not-object-reject-bigint.js","test/built-ins/Promise/allSettledKeyed/arg-not-object-reject.js","test/built-ins/Promise/allSettledKeyed/invoke-then-not-callable-reject.js","test/built-ins/Promise/allSettledKeyed/resolve-missing-reject-with-typeerror.js","test/built-ins/Promise/allSettledKeyed/resolve-not-callable-reject-with-typeerror.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryAbrupt"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/capability-resolve-throws-reject.js","test/built-ins/Promise/allKeyed/get-value-throws-reject.js","test/built-ins/Promise/allKeyed/getownproperty-throws.js","test/built-ins/Promise/allKeyed/invoke-resolve-error-reject.js","test/built-ins/Promise/allKeyed/invoke-resolve-get-error-reject.js","test/built-ins/Promise/allKeyed/invoke-then-error-reject.js","test/built-ins/Promise/allKeyed/invoke-then-get-error-reject.js","test/built-ins/Promise/allKeyed/ownkeys-throws.js","test/built-ins/Promise/allSettledKeyed/capability-resolve-throws-reject.js","test/built-ins/Promise/allSettledKeyed/get-value-throws-reject.js","test/built-ins/Promise/allSettledKeyed/getownproperty-throws.js","test/built-ins/Promise/allSettledKeyed/invoke-resolve-error-reject.js","test/built-ins/Promise/allSettledKeyed/invoke-resolve-get-error-reject.js","test/built-ins/Promise/allSettledKeyed/invoke-then-error-reject.js","test/built-ins/Promise/allSettledKeyed/invoke-then-get-error-reject.js","test/built-ins/Promise/allSettledKeyed/ownkeys-throws.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionaryGate"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/capability-executor-not-callable.js","test/built-ins/Promise/allKeyed/ctx-ctor-constructed.js","test/built-ins/Promise/allKeyed/ctx-ctor-throws.js","test/built-ins/Promise/allKeyed/ctx-non-ctor.js","test/built-ins/Promise/allSettledKeyed/capability-executor-not-callable.js","test/built-ins/Promise/allSettledKeyed/ctx-ctor-constructed.js","test/built-ins/Promise/allSettledKeyed/ctx-ctor-throws.js","test/built-ins/Promise/allSettledKeyed/ctx-non-ctor.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionarySurface"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/extensible.js","test/built-ins/Promise/allKeyed/proto.js","test/built-ins/Promise/allSettledKeyed/extensible.js","test/built-ins/Promise/allSettledKeyed/proto.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionarySurfaceProperty"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/length.js","test/built-ins/Promise/allKeyed/name.js","test/built-ins/Promise/allKeyed/prop-desc.js","test/built-ins/Promise/allSettledKeyed/length.js","test/built-ins/Promise/allSettledKeyed/name.js","test/built-ins/Promise/allSettledKeyed/prop-desc.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "promiseDictionarySurfaceConstruct"
    and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/built-ins/Promise/allKeyed/not-a-constructor.js","test/built-ins/Promise/allSettledKeyed/not-a-constructor.js"]
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipBasic"
    and .modes == ["sloppy","strict"])] | length) == 6
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipPadding"
    and .modes == ["sloppy","strict"])] | length) == 2
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipProxy"
    and .modes == ["sloppy","strict"])] | length) == 3
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipResult"
    and .modes == ["sloppy","strict"])] | length) == 2
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipRows"
    and .modes == ["sloppy","strict"])] | length) == 3
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipRowsArray"
    and .modes == ["sloppy","strict"])] | length) == 8
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipRowsProperties"
    and .modes == ["sloppy","strict"])] | length) == 1
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipOpen"
    and .modes == ["sloppy","strict"])] | length) == 10
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipGate"
    and .modes == ["sloppy","strict"])] | length) == 15
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipIntrinsic"
    and .modes == ["sloppy","strict"])] | length) == 2
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZip"
    and .modes == ["sloppy","strict"])] | length) == 6
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorZipArray"
    and .modes == ["sloppy","strict"])] | length) == 18
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorJoin"
    and .modes == ["sloppy","strict"])] | length) == 14
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorDraftMethods"
    and .modes == ["sloppy","strict"])] | length) == 9
  and ([.kernelOnly.proofs[] | select(.profile == "iteratorJoinConstructor"
    and .modes == ["sloppy","strict"])] | length) == 1
  and kernelEvidence(.summary.composition.profiles)
  and (.summary.composition.profiles | has("asyncIteratorClose"))
  and (.kernelOnly.proofs | length) == .summary.unobserved.files
  and ([.kernelOnly.proofs[].modes | length] | add) == .summary.unobserved.variants
  and ([.kernelOnly.proofs[] | select(.profile == "resourceErrors" and .modes == ["sloppy","strict"] and stopsBeforeEntry)] | length) == 4
  and ([.kernelOnly.proofs[] | select(.profile == "asyncDynamicCycle"
    and (.dependencies | length) == 5 and .modes == ["sloppy","strict"])] | length) == 1
  and ([.kernelOnly.proofs[] | select(.profile == "asyncIteratorClose"
    and .modes == ["sloppy","strict"] and .path == "test/built-ins/Array/fromAsync/mapfn-throws-close-rejection-not-masked.js")] | length) == 1
  and .summary.kernel.files == (.summary.totals.proved + .summary.divergences.files + .summary.unobserved.files)
  and .summary.kernel.variants == (.observations + .differences.observations + .summary.unobserved.variants)
  and (.summary | all(["parse", "resolution", "runtime"][] as $p | .kernel.phases[$p].files == .phases[$p].files and .kernel.phases[$p].variants == .phases[$p].variants; .))
  and .summary.phases.parse.files == 4813 and .summary.phases.parse.remaining == 59
  and checkedEarlyErrors
  and .summary.phases.resolution.remaining == 1 and .summary.phases.runtime.remaining == 1;

def syntaxAndObjects:
  .profiles.runtime.files >= 31 and .profiles.runtime.variants >= 57
  and .profiles.lexicalErrors.files >= 50 and .profiles.control.files >= 196
  and .profiles.rawErrors.files >= 22 and .profiles.resourceErrors.files >= 20
  and .profiles.binding.files >= 4234 and .profiles.bindingCompare.files >= 56
  and .profiles.bindingProperties.files >= 168
  and .profiles.write.files >= 428 and .profiles.writeProperties.files >= 52
  and .profiles.writeCompareProperties.files >= 6 and .profiles.writeCompare.files >= 2
  and .profiles.yieldAssignment.files >= 48 and .profiles.loopExit.files >= 12
  and .profiles.arrayCallbackFrames.files >= 229 and .profiles.arrayCallbackFrames.variants >= 458
  and .profiles.arraySpeciesProbe.files >= 5 and .profiles.arraySpeciesProbe.variants >= 10
  and .profiles.arraySpeciesCapture.files >= 7 and .profiles.arraySpeciesCapture.variants >= 14
  and .profiles.objectLiteral.files >= 36 and .profiles.objectLiteral.variants >= 72
  and .profiles.generatorMethod.files >= 68 and .profiles.generatorMethod.variants >= 127
  and .profiles.typedArrayConstructor.files >= 33 and .profiles.typedArrayConstructor.variants >= 66
  and .profiles.typedArrayInheritance.files >= 86 and .profiles.typedArrayInheritance.variants >= 172
  and .profiles.typedArrayConcrete.files >= 22 and .profiles.typedArrayConcrete.variants >= 44
  and .profiles.typedArrayConcreteProperty.files >= 38 and .profiles.typedArrayConcreteProperty.variants >= 76
  and .profiles.typedArrayConcreteConstructor.files >= 11 and .profiles.typedArrayConcreteConstructor.variants >= 22
  and .profiles.dataViewBrand.files >= 48 and .profiles.dataViewBrand.variants >= 96
  and .profiles.dataViewRange.files >= 140 and .profiles.dataViewRange.variants >= 280
  and .profiles.dataViewDetach.files >= 74 and .profiles.dataViewDetach.variants >= 148
  and .profiles.dataViewResize.files >= 22 and .profiles.dataViewResize.variants >= 44
  and .profiles.typedArrayDelete.files >= 1 and .profiles.typedArrayDelete.variants >= 2
  and .profiles.typedArrayDirectWrite.files >= 7 and .profiles.typedArrayDirectWrite.variants >= 14
  and .profiles.typedArrayUpdateDetach.files >= 10 and .profiles.typedArrayUpdateDetach.variants >= 20
  and .profiles.typedArrayUpdate.files >= 47 and .profiles.typedArrayUpdate.variants >= 94
  and .profiles.typedArrayIndexRealm.files >= 12 and .profiles.typedArrayIndexRealm.variants >= 24
  and .profiles.typedArrayDeleteDetach.files >= 5 and .profiles.typedArrayDeleteDetach.variants >= 10
  and .profiles.typedArrayDeleteStrict.files >= 12 and .profiles.typedArrayDeleteStrict.variants == .profiles.typedArrayDeleteStrict.files
  and .profiles.typedArrayDeleteSloppy.files >= 12 and .profiles.typedArrayDeleteSloppy.variants == .profiles.typedArrayDeleteSloppy.files
  and .profiles.typedArrayOrdinary.files >= 32 and .profiles.typedArrayOrdinary.variants >= 64
  and .profiles.typedArrayOrdinaryDetach.files >= 19 and .profiles.typedArrayOrdinaryDetach.variants >= 38
  and .profiles.typedArrayIndex.files >= 28 and .profiles.typedArrayIndex.variants >= 56
  and .profiles.typedArrayIndexDetach.files >= 8 and .profiles.typedArrayIndexDetach.variants >= 16
  and .profiles.typedArrayDetach.files >= 62 and .profiles.typedArrayDetach.variants >= 124
  and .profiles.typedArrayResize.files >= 50 and .profiles.typedArrayResize.variants >= 100
  and .profiles.protoRealm.files >= 38 and .profiles.protoRealm.variants >= 76
  and .profiles.proxyOrigin.files >= 65 and .profiles.proxyOrigin.variants >= 130
  and .profiles.proxyOriginRealm.files >= 32 and .profiles.proxyOriginRealm.variants >= 64
  and .profiles.dataViewConstruct.files >= 11 and .profiles.dataViewConstruct.variants >= 22
  and .profiles.dataViewConstructDetach.files >= 1 and .profiles.dataViewConstructDetach.variants >= 2
  and .profiles.proxyEffects.files >= 55 and .profiles.proxyEffects.variants >= 108
  and .profiles.dataViewDirect.files >= 42 and .profiles.dataViewDirect.variants >= 84
  and .profiles.dataViewAccess.files >= 10 and .profiles.dataViewAccess.variants >= 20
  and .profiles.dataViewAccessProperties.files >= 11 and .profiles.dataViewAccessProperties.variants >= 22
  and .profiles.dataViewShared.files >= 9 and .profiles.dataViewShared.variants >= 18
  and .profiles.dataViewPrimitive.files >= 2 and .profiles.dataViewPrimitive.variants >= 4
  and (.harnessProofs["byteConversionValues.js"] |
    .sha256 == "33d19f8bec615dcaf7a99298035df4f7155fe371ff33e54fef2fdb78b658c3da" and
    .bytes == 20501 and .audit["JsProof.Test262.ByteConversionValues.verified"] == ["propext"])
  and .profiles.dataViewConversion.files >= 10 and .profiles.dataViewConversion.variants >= 20
  and .profiles.typedArrayConversion.files >= 8 and .profiles.typedArrayConversion.variants >= 16
  and .profiles.promiseDictionarySurfaceTry.files >= 1 and .profiles.promiseDictionarySurfaceTry.variants == 2 * .profiles.promiseDictionarySurfaceTry.files
  and .profiles.promiseStatic.files >= 37 and .profiles.promiseStatic.variants >= 74
  and .profiles.promiseExecutor.files >= 18 and .profiles.promiseExecutor.variants >= 36
  and .profiles.promiseBarrier.files >= 19 and .profiles.promiseBarrier.variants >= 38
  and .profiles.promiseBarrierHelper.files >= 9 and .profiles.promiseBarrierHelper.variants >= 18
  and .profiles.promiseTail.files >= 1 and .profiles.promiseTail.variants >= 2
  and .profiles.promiseIdentity.files >= 2 and .profiles.promiseIdentity.variants >= 4
  and .profiles.promiseFollow.files >= 4 and .profiles.promiseFollow.variants >= 8
  and .profiles.promiseBirth.files >= 7 and .profiles.promiseBirth.variants >= 12
  and .profiles.promiseSurface.files >= 12 and .profiles.promiseSurface.variants >= 24
  and .profiles.promiseSurfaceHelper.files >= 8 and .profiles.promiseSurfaceHelper.variants >= 16
  and .profiles.promiseSurfaceConstructor.files >= 1 and .profiles.promiseSurfaceConstructor.variants >= 2
  and .profiles.promiseLift.files >= 24 and .profiles.promiseLift.variants >= 48
  and .profiles.promiseLiftConstructor.files >= 1 and .profiles.promiseLiftConstructor.variants >= 2
  and .profiles.promiseFlow.files >= 27 and .profiles.promiseFlow.variants >= 54
  and .profiles.promiseCallable.files >= 27 and .profiles.promiseCallable.variants >= 54
  and .profiles.promiseCallableConstructor.files >= 1 and .profiles.promiseCallableConstructor.variants >= 2
  and .profiles.promiseCallableProperty.files >= 14 and .profiles.promiseCallableProperty.variants >= 28
  and .profiles.proxyCreate.files >= 33 and .profiles.proxyCreate.variants >= 66
  and .profiles.proxyCreateConstructor.files >= 2 and .profiles.proxyCreateConstructor.variants >= 4
  and .profiles.proxyCreateProperty.files >= 2 and .profiles.proxyCreateProperty.variants >= 4
  and .profiles.proxyCall.files >= 17 and .profiles.proxyCall.variants >= 34
  and .profiles.proxyCallHelper.files >= 5 and .profiles.proxyCallHelper.variants >= 10
  and .profiles.proxyPrototype.files >= 28 and .profiles.proxyPrototype.variants >= 56
  and .profiles.proxyWith.files >= 17 and .profiles.proxyWith.variants >= 17
  and .profiles.proxyWithLog.files >= 2 and .profiles.proxyWithLog.variants >= 2
  and .profiles.proxyWithProperty.files >= 1 and .profiles.proxyWithProperty.variants >= 1
  and .profiles.intrinsicType.files >= 64 and .profiles.intrinsicType.variants >= 128
  and .profiles.typedArrayBigConversion.files >= 3 and .profiles.typedArrayBigConversion.variants >= 6
  and .profiles.enumerateTraps.files >= 2 and .profiles.enumerateTraps.variants >= 4
  and .profiles.enumerateTrapsCompare.files >= 1 and .profiles.enumerateTrapsCompare.variants >= 2
  and .profiles.enumerateProxy.files >= 12 and .profiles.enumerateProxy.variants >= 24
  and .profiles.enumerate.files >= 55 and .profiles.enumerate.variants >= 110
  and .profiles.enumerateCompare.files >= 21 and .profiles.enumerateCompare.variants >= 42
  and .profiles.intrinsicVerify.files >= 130 and .profiles.intrinsicVerify.variants >= 260
  and .profiles.primitiveProto.files >= 30 and .profiles.primitiveProto.variants >= 60
  and .profiles.primitiveDescriptor.files >= 29 and .profiles.primitiveDescriptor.variants >= 58
  and .profiles.legacyAccessors.files >= 38 and .profiles.legacyAccessors.variants == 2 * .profiles.legacyAccessors.files
  and .profiles.legacyAccessorsHelper.files >= 16 and .profiles.legacyAccessorsHelper.variants == 2 * .profiles.legacyAccessorsHelper.files
  and .profiles.objectCreateTail.files >= 1 and .profiles.objectCreateTail.variants == 2 * .profiles.objectCreateTail.files
  and .profiles.objectCreateHelper.files >= 1 and .profiles.objectCreateHelper.variants == 2 * .profiles.objectCreateHelper.files
  and .profiles.symbolAutoBoxStrict.files >= 1 and .profiles.symbolAutoBoxStrict.variants == .profiles.symbolAutoBoxStrict.files
  and .profiles.symbolAutoBoxSloppy.files >= 1 and .profiles.symbolAutoBoxSloppy.variants == .profiles.symbolAutoBoxSloppy.files
  and .profiles.symbolWriteStrict.files >= 1 and .profiles.symbolWriteStrict.variants == .profiles.symbolWriteStrict.files
  and .profiles.symbolWriteSloppy.files >= 1 and .profiles.symbolWriteSloppy.variants == .profiles.symbolWriteSloppy.files
  and .profiles.symbolDescriptor.files >= 4 and .profiles.symbolDescriptor.variants == 2 * .profiles.symbolDescriptor.files
  and .profiles.objectCreate.files >= 66 and .profiles.objectCreate.variants == 2 * .profiles.objectCreate.files
  and .profiles.wrapperConversion.files >= 2 and .profiles.wrapperConversion.variants == 2 * .profiles.wrapperConversion.files
  and .profiles.objectLocale.files >= 7 and .profiles.objectLocale.variants == 2 * .profiles.objectLocale.files
  and .profiles.objectLocaleHelper.files >= 1 and .profiles.objectLocaleHelper.variants == 2 * .profiles.objectLocaleHelper.files
  and .profiles.objectLocaleStrict.files >= 2 and .profiles.objectLocaleStrict.variants == .profiles.objectLocaleStrict.files
  and .profiles.boxedMethod.files >= 26 and .profiles.boxedMethod.variants == 2 * .profiles.boxedMethod.files
  and .profiles.objectTag.files >= 37 and .profiles.objectTag.variants == 2 * .profiles.objectTag.files
  and .profiles.stringMethodRealm.files >= 2 and .profiles.stringMethodRealm.variants == 2 * .profiles.stringMethodRealm.files
  and .profiles.stringMethod.files >= 6 and .profiles.stringMethod.variants == 2 * .profiles.stringMethod.files
  and .profiles.methodTraits.files >= 100 and .profiles.methodTraits.variants == 2 * .profiles.methodTraits.files
  and .profiles.methodReadonly.files >= 21 and .profiles.methodReadonly.variants == 2 * .profiles.methodReadonly.files
  and .profiles.stringObserver.files >= 2 and .profiles.stringObserver.variants == 2 * .profiles.stringObserver.files
  and .profiles.memberIdentifier.files >= 49 and .profiles.memberIdentifier.variants == 2 * .profiles.memberIdentifier.files
  and .profiles.assignmentProperty.files >= 9 and .profiles.assignmentProperty.variants == 2 * .profiles.assignmentProperty.files
  and ([.differences.proofs[] | select(.profile == "assignmentEnv")] | length) == 6
  and .profiles.assignmentVariable.files >= 13 and .profiles.assignmentVariable.variants == 2 * .profiles.assignmentVariable.files
  and .profiles.assignmentGlobal.files >= 4 and .profiles.assignmentGlobal.variants == .profiles.assignmentGlobal.files
  and .profiles.stringReplace.files >= 8 and .profiles.stringReplace.variants == 2 * .profiles.stringReplace.files
  and .profiles.assignmentReadonly.files >= 7 and .profiles.assignmentReadonly.variants == .profiles.assignmentReadonly.files
  and .profiles.assignmentSilent.files >= 2 and .profiles.assignmentSilent.variants == .profiles.assignmentSilent.files
  and .profiles.assignmentDeleted.files >= 2 and .profiles.assignmentDeleted.variants == .profiles.assignmentDeleted.files
  and .profiles.assignmentDescriptor.files >= 3 and .profiles.assignmentDescriptor.variants == 2 * .profiles.assignmentDescriptor.files
  and .profiles.stringSplit.files >= 74 and .profiles.stringSplit.variants == 2 * .profiles.stringSplit.files
  and .profiles.stringProtocolUnrelated.files >= 1 and .profiles.stringProtocolUnrelated.variants == 2 * .profiles.stringProtocolUnrelated.files
  and .profiles.assignmentClose.files >= 4 and .profiles.assignmentClose.variants == 2 * .profiles.assignmentClose.files
  and .profiles.stringGuard.files >= 15 and .profiles.stringGuard.variants == 2 * .profiles.stringGuard.files
  and .profiles.assignmentOrder.files >= 2 and .profiles.assignmentOrder.variants == 2 * .profiles.assignmentOrder.files
  and .profiles.assignmentOrderWith.files >= 1 and .profiles.assignmentOrderWith.variants == .profiles.assignmentOrderWith.files
  and .profiles.assignmentPattern.files >= 1 and .profiles.assignmentPattern.variants == 2 * .profiles.assignmentPattern.files
  and .profiles.stringHook.files >= 9 and .profiles.stringHook.variants == 2 * .profiles.stringHook.files
  and ([.differences.proofs[] | select(.profile == "deleteReference")] | length) == 1;

def referencesAndGenerators:
  .profiles.deleteReference.files >= 9 and .profiles.deleteReference.variants == 2 * .profiles.deleteReference.files
  and .profiles.deleteOrdinary.files >= 7 and .profiles.deleteOrdinary.variants == 2 * .profiles.deleteOrdinary.files
  and .profiles.deleteOrdinarySloppy.files >= 12 and .profiles.deleteOrdinarySloppy.variants == .profiles.deleteOrdinarySloppy.files
  and .profiles.deleteOrdinaryStrict.files >= 2 and .profiles.deleteOrdinaryStrict.variants == .profiles.deleteOrdinaryStrict.files
  and .profiles.stringSplitOrder.files >= 6 and .profiles.stringSplitOrder.variants == 2 * .profiles.stringSplitOrder.files
  and .profiles.stringSplitProbe.files >= 9 and .profiles.stringSplitProbe.variants == 2 * .profiles.stringSplitProbe.files
  and .profiles.deleteArgs.files >= 1 and .profiles.deleteArgs.variants == 2 * .profiles.deleteArgs.files
  and .profiles.deleteArgsSloppy.files >= 3 and .profiles.deleteArgsSloppy.variants == .profiles.deleteArgsSloppy.files
  and .profiles.stringFlags.files >= 4 and .profiles.stringFlags.variants == 2 * .profiles.stringFlags.files
  and .profiles.deleteScript.files >= 13 and .profiles.deleteScript.variants == 2 * .profiles.deleteScript.files
  and .profiles.deleteScriptSloppy.files >= 10 and .profiles.deleteScriptSloppy.variants == .profiles.deleteScriptSloppy.files
  and .profiles.stringPoison.files >= 7 and .profiles.stringPoison.variants == 2 * .profiles.stringPoison.files
  and .profiles.dynamicYieldStar.files >= 1 and .profiles.dynamicYieldStar.variants == 2 * .profiles.dynamicYieldStar.files
  and .profiles.numeral.files >= 98 and .profiles.numeral.variants == 2 * .profiles.numeral.files
  and .profiles.numeralSloppy.files >= 2 and .profiles.numeralSloppy.variants == .profiles.numeralSloppy.files
  and .profiles.numeralEval.files >= 1 and .profiles.numeralEval.variants == .profiles.numeralEval.files
  and .profiles.deleteFinal.files >= 1 and .profiles.deleteFinal.variants == 2 * .profiles.deleteFinal.files
  and .profiles.deleteFinalStrict.files >= 2 and .profiles.deleteFinalStrict.variants == .profiles.deleteFinalStrict.files
  and .profiles.regexpFlags.files >= 13 and .profiles.regexpFlags.variants == 2 * .profiles.regexpFlags.files
  and .profiles.regexpFlagProperty.files >= 22 and .profiles.regexpFlagProperty.variants == 2 * .profiles.regexpFlagProperty.files
  and .profiles.superUnbound.files >= 4 and .profiles.superUnbound.variants == 2 * .profiles.superUnbound.files
  and .profiles.moduleAsyncDynamicMeta.files >= 1 and .profiles.moduleAsyncDynamicMeta.variants == .profiles.moduleAsyncDynamicMeta.files
  and .profiles.regexpFlagDescriptor.files >= 11 and .profiles.regexpFlagDescriptor.variants == 2 * .profiles.regexpFlagDescriptor.files
  and .profiles.superMethod.files >= 17 and .profiles.superMethod.variants == 2 * .profiles.superMethod.files
  and .profiles.regexpFlagAccess.files >= 30 and .profiles.regexpFlagAccess.variants == 2 * .profiles.regexpFlagAccess.files
  and .profiles.regexpFlagRealm.files >= 8 and .profiles.regexpFlagRealm.variants == 2 * .profiles.regexpFlagRealm.files
  and .profiles.superErrors.files >= 14 and .profiles.superErrors.variants == 2 * .profiles.superErrors.files
  and .profiles.superErrorsStrict.files >= 2 and .profiles.superErrorsStrict.variants == .profiles.superErrorsStrict.files
  and .profiles.superErrorsSloppy.files >= 2 and .profiles.superErrorsSloppy.variants == .profiles.superErrorsSloppy.files
  and .profiles.regexpFlagWrite.files >= 3 and .profiles.regexpFlagWrite.variants == 2 * .profiles.regexpFlagWrite.files
  and .profiles.superCalls.files >= 7 and .profiles.superCalls.variants == 2 * .profiles.superCalls.files
  and .profiles.superCallsRealm.files >= 1 and .profiles.superCallsRealm.variants == 2 * .profiles.superCallsRealm.files
  and .profiles.stringMatcher.files >= 3 and .profiles.stringMatcher.variants == 2 * .profiles.stringMatcher.files
  and ([.proofs[] | select(.path | startswith("test/language/expressions/super/"))] |
    length == 94 and ([.[].modes | length] | add) == 184)
  and .profiles.superKey.files >= 4 and .profiles.superKey.variants == 2 * .profiles.superKey.files
  and .profiles.stringNonCallable.files >= 1 and .profiles.stringNonCallable.variants == 2 * .profiles.stringNonCallable.files
  and .profiles.superPoison.files >= 4 and .profiles.superPoison.variants == 2 * .profiles.superPoison.files
  and .profiles.stringMatchCreation.files >= 2 and .profiles.stringMatchCreation.variants == 2 * .profiles.stringMatchCreation.files
  and .profiles.asyncForbidden.files >= 85 and .profiles.asyncForbidden.variants == .profiles.asyncForbidden.files
  and .profiles.classDefault.files >= 11 and .profiles.classDefault.variants == 2 * .profiles.classDefault.files
  and .profiles.stringMatchIterator.files >= 2 and .profiles.stringMatchIterator.variants == 2 * .profiles.stringMatchIterator.files
  and .profiles.binary.files >= 638 and .profiles.binary.variants == 2 * .profiles.binary.files
  and .profiles.binarySloppy.files >= 21 and .profiles.binarySloppy.variants == .profiles.binarySloppy.files
  and .profiles.stringReplacer.files >= 2 and .profiles.stringReplacer.variants == 2 * .profiles.stringReplacer.files
  and .profiles.classSuper.files >= 8 and .profiles.classSuper.variants == 2 * .profiles.classSuper.files
  and .profiles.operatorGroups.files >= 39 and .profiles.operatorGroups.variants == 2 * .profiles.operatorGroups.files
  and .profiles.classOverride.files >= 5 and .profiles.classOverride.variants == 2 * .profiles.classOverride.files
  and .profiles.stringCallback.files >= 3 and .profiles.stringCallback.variants == 2 * .profiles.stringCallback.files
  and .profiles.stringCallbackLog.files >= 2 and .profiles.stringCallbackLog.variants == 2 * .profiles.stringCallbackLog.files
  and ([.proofs[] | select(.path | startswith("test/built-ins/AsyncFromSyncIteratorPrototype/"))] |
    length == 38 and ([.[].modes | length] | add) == 76)
  and .profiles.asyncFromSync.files >= 20 and .profiles.asyncFromSync.variants == 2 * .profiles.asyncFromSync.files
  and .profiles.syncAdapterPromise.files >= 1 and .profiles.syncAdapterPromise.variants == 2 * .profiles.syncAdapterPromise.files
  and .profiles.classExtends.files >= 13 and .profiles.classExtends.variants == 2 * .profiles.classExtends.files
  and .profiles.asyncFromHelpers.files >= 17 and .profiles.asyncFromHelpers.variants == 2 * .profiles.asyncFromHelpers.files
  and .profiles.stringCast.files >= 6 and .profiles.stringCast.variants == 2 * .profiles.stringCast.files
  and .profiles.classStatic.files >= 9 and .profiles.classStatic.variants == 2 * .profiles.classStatic.files
  and .profiles.classStaticOrder.files >= 2 and .profiles.classStaticOrder.variants == 2 * .profiles.classStaticOrder.files
  and .profiles.stringNullReplace.files >= 2 and .profiles.stringNullReplace.variants == 2 * .profiles.stringNullReplace.files
  and .profiles.stringNullSplit.files >= 1 and .profiles.stringNullSplit.variants == 2 * .profiles.stringNullSplit.files
  and .profiles.stringNullMatch.files >= 2 and .profiles.stringNullMatch.variants == 2 * .profiles.stringNullMatch.files
  and .profiles.classSchedule.files >= 4 and .profiles.classSchedule.variants == 2 * .profiles.classSchedule.files
  and .profiles.classScheduleProperties.files >= 10 and .profiles.classScheduleProperties.variants == 2 * .profiles.classScheduleProperties.files
  and .profiles.generatorAsyncMeta.files >= 4 and .profiles.generatorAsyncMeta.variants == 2 * .profiles.generatorAsyncMeta.files
  and .profiles.generatorAsyncMetaDynamic.files >= 2 and .profiles.generatorAsyncMetaDynamic.variants == 2 * .profiles.generatorAsyncMetaDynamic.files
  and .profiles.generatorAsyncMetaDynamicProperty.files >= 3 and .profiles.generatorAsyncMetaDynamicProperty.variants == 2 * .profiles.generatorAsyncMetaDynamicProperty.files
  and .profiles.generatorAsyncMetaProperty.files >= 20 and .profiles.generatorAsyncMetaProperty.variants == 2 * .profiles.generatorAsyncMetaProperty.files
  and .profiles.stringCallable.files >= 1 and .profiles.stringCallable.variants == 2 * .profiles.stringCallable.files
  and .profiles.classShape.files >= 12 and .profiles.classShape.variants == 2 * .profiles.classShape.files
  and ([.proofs[] | select(.path | startswith("test/built-ins/AsyncGeneratorFunction/"))] |
    length == 23 and ([.[].modes | length] | add) == 46)
  and ([.proofs[] | select(.path | startswith("test/built-ins/AsyncFunction/"))] |
    length == 18 and ([.[].modes | length] | add) == 36)
  and ([.proofs[] | select(.path | startswith("test/built-ins/AsyncGeneratorPrototype/"))] |
    length == 48 and ([.[].modes | length] | add) == 96)
  and .profiles.asyncGeneratorReentry.files >= 5 and .profiles.asyncGeneratorReentry.variants == 2 * .profiles.asyncGeneratorReentry.files
  and .profiles.generatorSyncPromise.files >= 2 and .profiles.generatorSyncPromise.variants == 2 * .profiles.generatorSyncPromise.files
  and .profiles.classAsi.files >= 8 and .profiles.classAsi.variants == 2 * .profiles.classAsi.files
  and .profiles.stringEntrance.files >= 9 and .profiles.stringEntrance.variants == 2 * .profiles.stringEntrance.files
  and .profiles.binaryEffects.files >= 19 and .profiles.binaryEffects.variants == 2 * .profiles.binaryEffects.files
  and .profiles.asyncGeneratorConstruct.files >= 6 and .profiles.asyncGeneratorConstruct.variants == 2 * .profiles.asyncGeneratorConstruct.files
  and .profiles.generatorConstructRealm.files >= 1 and .profiles.generatorConstructRealm.variants == 2 * .profiles.generatorConstructRealm.files
  and .profiles.generatorConstructRealms.files >= 1 and .profiles.generatorConstructRealms.variants == 2 * .profiles.generatorConstructRealms.files
  and .profiles.classPrivateOrder.files >= 9 and .profiles.classPrivateOrder.variants == 2 * .profiles.classPrivateOrder.files
  and .profiles.stringCase.files >= 6 and .profiles.stringCase.variants == 2 * .profiles.stringCase.files
  and .profiles.operatorSequence.files >= 12 and .profiles.operatorSequence.variants == 2 * .profiles.operatorSequence.files
  and (.localeUnicode | .locale == "en-US" and .files == 6 and .variants == 12 and .lower == 326 and .upper == 286)
  and .localeUnicode.unicode == .localeASCII.unicode
  and .localeUnicode.files == .profiles.stringLocaleUnicode.files
  and (.localeASCII | .locale == "en-US" and .lower == 15 and .upper == 15 and (.unicode | type) == "string"
       and .files == 28 and .variants == 56)
  and .localeASCII.files == (.profiles.stringLocaleLegacy.files + .profiles.stringLocaleFields.files
    + .profiles.stringLocaleEval.files + .profiles.stringLocaleFallback.files)
  and .profiles.stringLocaleUnicode.files >= 6 and .profiles.stringLocaleUnicode.variants == 2 * .profiles.stringLocaleUnicode.files
  and .profiles.stringLocaleLegacy.files >= 16 and .profiles.stringLocaleLegacy.variants == 2 * .profiles.stringLocaleLegacy.files
  and .profiles.stringLocaleFields.files >= 6 and .profiles.stringLocaleFields.variants == 2 * .profiles.stringLocaleFields.files
  and .profiles.stringLocaleFallback.files >= 4 and .profiles.stringLocaleFallback.variants == 2 * .profiles.stringLocaleFallback.files
  and .profiles.stringLocaleEval.files >= 2 and .profiles.stringLocaleEval.variants == 2 * .profiles.stringLocaleEval.files
  and .profiles.stringCaseLegacy.files >= 16 and .profiles.stringCaseLegacy.variants == 2 * .profiles.stringCaseLegacy.files
  and .profiles.classPrivateBase.files >= 2 and .profiles.classPrivateBase.variants == 2 * .profiles.classPrivateBase.files
  and .profiles.generatorAsyncFactory.files >= 8 and .profiles.generatorAsyncFactory.variants == 2 * .profiles.generatorAsyncFactory.files
  and .profiles.generatorAsyncFactoryDynamic.files >= 2 and .profiles.generatorAsyncFactoryDynamic.variants == 2 * .profiles.generatorAsyncFactoryDynamic.files
  and .profiles.generatorAsyncFactoryProperty.files >= 6 and .profiles.generatorAsyncFactoryProperty.variants == 2 * .profiles.generatorAsyncFactoryProperty.files
  and .profiles.generatorAsyncFactoryIntrinsic.files >= 1 and .profiles.generatorAsyncFactoryIntrinsic.variants == 2 * .profiles.generatorAsyncFactoryIntrinsic.files
  and .profiles.generatorAsyncFactoryRealm.files >= 1 and .profiles.generatorAsyncFactoryRealm.variants == 2 * .profiles.generatorAsyncFactoryRealm.files
  and .profiles.classPrivateMembers.files >= 9 and .profiles.classPrivateMembers.variants == 2 * .profiles.classPrivateMembers.files
  and .profiles.generatorAsyncFactoryStar.files >= 1 and .profiles.generatorAsyncFactoryStar.variants == 2 * .profiles.generatorAsyncFactoryStar.files
  and ([.proofs[] | select(.path | startswith("test/built-ins/String/prototype/normalize/"))] |
    length == 14 and ([.[].modes | length] | add) == 28)
  and .profiles.stringNormalize.files >= 3 and .profiles.stringNormalize.variants == 2 * .profiles.stringNormalize.files
  and .profiles.classPrivateFields.files >= 9 and .profiles.classPrivateFields.variants == 2 * .profiles.classPrivateFields.files
  and .profiles.stringCaseChecks.files >= 4 and .profiles.stringCaseChecks.variants == 2 * .profiles.stringCaseChecks.files
  and .profiles.asyncSourceText.files >= 51 and .profiles.asyncSourceText.variants == 2 * .profiles.asyncSourceText.files
  and .profiles.asyncSourceDynamic.files >= 4 and .profiles.asyncSourceDynamic.variants == 2 * .profiles.asyncSourceDynamic.files
  and .profiles.asyncNativeError.files >= 5 and .profiles.asyncNativeError.variants == 2 * .profiles.asyncNativeError.files
  and .profiles.stringCaseEval.files >= 2 and .profiles.stringCaseEval.variants == 2 * .profiles.stringCaseEval.files
  and .profiles.stringCaseFallback.files >= 4 and .profiles.stringCaseFallback.variants == 2 * .profiles.stringCaseFallback.files
  and .profiles.classPrivateShared.files >= 18 and .profiles.classPrivateShared.variants == 2 * .profiles.classPrivateShared.files
  and .profiles.stringCaseProjection.files >= 2 and .profiles.stringCaseProjection.variants == 2 * .profiles.stringCaseProjection.files
  and .profiles.operatorTables.files >= 46 and .profiles.operatorTables.variants == 2 * .profiles.operatorTables.files
  and .profiles.classFieldValue.files >= 14 and .profiles.classFieldValue.variants == 2 * .profiles.classFieldValue.files
  and .profiles.asyncNamedScopeSloppy.files >= 6 and .profiles.asyncNamedScopeSloppy.variants == .profiles.asyncNamedScopeSloppy.files
  and .profiles.asyncNamedScopeStrict.files >= 6 and .profiles.asyncNamedScopeStrict.variants == .profiles.asyncNamedScopeStrict.files
  and .profiles.namedScopeSloppy.files >= 6 and .profiles.namedScopeSloppy.variants == .profiles.namedScopeSloppy.files
  and .profiles.namedScopeStrict.files >= 6 and .profiles.namedScopeStrict.variants == .profiles.namedScopeStrict.files
  and .profiles.stringAbrupt.files >= 12 and .profiles.stringAbrupt.variants == 2 * .profiles.stringAbrupt.files
  and .profiles.stringConcat.files >= 11 and .profiles.stringConcat.variants == 2 * .profiles.stringConcat.files
  and .profiles.classSpecial.files >= 8 and .profiles.classSpecial.variants == 2 * .profiles.classSpecial.files
  and .profiles.classSpecialProperties.files >= 4 and .profiles.classSpecialProperties.variants == 2 * .profiles.classSpecialProperties.files
  and .profiles.withMaskSloppy.files >= 10 and .profiles.withMaskSloppy.variants == .profiles.withMaskSloppy.files
  and .profiles.asyncWithMaskSloppy.files >= 14 and .profiles.asyncWithMaskSloppy.variants == .profiles.asyncWithMaskSloppy.files
  and .profiles.stringConcatEffect.files >= 2 and .profiles.stringConcatEffect.variants == 2 * .profiles.stringConcatEffect.files
  and .profiles.classFieldKeys.files >= 4 and .profiles.classFieldKeys.variants == 2 * .profiles.classFieldKeys.files
  and .profiles.classFieldKeysLog.files >= 4 and .profiles.classFieldKeysLog.variants == 2 * .profiles.classFieldKeysLog.files
  and .profiles.asyncYieldFlow.files >= 7 and .profiles.asyncYieldFlow.variants == 2 * .profiles.asyncYieldFlow.files
  and .profiles.asyncYieldFlowConstructor.files >= 2 and .profiles.asyncYieldFlowConstructor.variants == 2 * .profiles.asyncYieldFlowConstructor.files
  and ([.proofs[] | select(.path | startswith("test/built-ins/Number/prototype/toString/"))] |
    length == 90 and ([.[].modes | length] | add) == 180)
  and .profiles.numberRadix.files >= 79 and .profiles.numberRadix.variants == 2 * .profiles.numberRadix.files
  and .profiles.stringIndexLoop.files >= 6 and .profiles.stringIndexLoop.variants == 2 * .profiles.stringIndexLoop.files
  and .profiles.radixAlphabet.files >= 1 and .profiles.radixAlphabet.variants == 2 * .profiles.radixAlphabet.files
  and .profiles.stringCharLoop.files >= 3 and .profiles.stringCharLoop.variants == 2 * .profiles.stringCharLoop.files
  and .profiles.yieldIdentifierSloppy.files >= 8 and .profiles.yieldIdentifierSloppy.variants == .profiles.yieldIdentifierSloppy.files
  and .profiles.asyncYieldIdentifierSloppy.files >= 8 and .profiles.asyncYieldIdentifierSloppy.variants == .profiles.asyncYieldIdentifierSloppy.files
  and .profiles.classFieldTrap.files >= 1 and .profiles.classFieldTrap.variants == 2 * .profiles.classFieldTrap.files
  and .profiles.classFieldTrapLog.files >= 1 and .profiles.classFieldTrapLog.variants == 2 * .profiles.classFieldTrapLog.files
  and .profiles.classFieldTrapStrict.files >= 1 and .profiles.classFieldTrapStrict.variants == .profiles.classFieldTrapStrict.files
  and .profiles.stringBorrowed.files >= 3 and .profiles.stringBorrowed.variants == 2 * .profiles.stringBorrowed.files;

def intrinsicsAndCalendars:
  .profiles.radixPoison.files >= 1 and .profiles.radixPoison.variants == 2 * .profiles.radixPoison.files
  and .profiles.stringOwnMethod.files >= 2 and .profiles.stringOwnMethod.variants == 2 * .profiles.stringOwnMethod.files
  and .profiles.asyncYieldTicks.files >= 3 and .profiles.asyncYieldTicks.variants == 2 * .profiles.asyncYieldTicks.files
  and .profiles.valueScripts.files >= 296 and .profiles.valueScripts.variants == 2 * .profiles.valueScripts.files
  and .profiles.stringFactory.files >= 6 and .profiles.stringFactory.variants == 2 * .profiles.stringFactory.files
  and .profiles.stringEvalCall.files >= 3 and .profiles.stringEvalCall.variants == 2 * .profiles.stringEvalCall.files
  and .profiles.classDescriptor.files >= 3 and .profiles.classDescriptor.variants == 2 * .profiles.classDescriptor.files
  and .profiles.classDescriptorProperties.files >= 2 and .profiles.classDescriptorProperties.variants == 2 * .profiles.classDescriptorProperties.files
  and .profiles.asyncYieldMethod.files >= 8 and .profiles.asyncYieldMethod.variants == 2 * .profiles.asyncYieldMethod.files
  and .profiles.stringPrimitiveCall.files >= 3 and .profiles.stringPrimitiveCall.variants == 2 * .profiles.stringPrimitiveCall.files
  and .profiles.classAccessorKeys.files >= 10 and .profiles.classAccessorKeys.variants == 2 * .profiles.classAccessorKeys.files
  and .profiles.stringAnnexSubstr.files >= 10 and .profiles.stringAnnexSubstr.variants == 2 * .profiles.stringAnnexSubstr.files
  and .profiles.stringAnnexProperties.files >= 3 and .profiles.stringAnnexProperties.variants == 2 * .profiles.stringAnnexProperties.files
  and .profiles.stringAnnexConstructor.files >= 1 and .profiles.stringAnnexConstructor.variants == 2 * .profiles.stringAnnexConstructor.files
  and .profiles.longLiteral.files >= 2 and .profiles.longLiteral.variants == 2 * .profiles.longLiteral.files
  and .profiles.evalDefaultSloppy.files >= 11 and .profiles.evalDefaultSloppy.variants == .profiles.evalDefaultSloppy.files
  and .profiles.asyncEvalDefaultSloppy.files >= 5 and .profiles.asyncEvalDefaultSloppy.variants == .profiles.asyncEvalDefaultSloppy.files
  and .profiles.classDynamic.files >= 3 and .profiles.classDynamic.variants == 2 * .profiles.classDynamic.files
  and .profiles.classDynamicProperties.files >= 5 and .profiles.classDynamicProperties.variants == 2 * .profiles.classDynamicProperties.files
  and .profiles.classArray.files >= 2 and .profiles.classArray.variants == 2 * .profiles.classArray.files
  and .profiles.classArrayCompare.files >= 2 and .profiles.classArrayCompare.variants == 2 * .profiles.classArrayCompare.files
  and .profiles.stringSubstrReference.files >= 1 and .profiles.stringSubstrReference.variants == 2 * .profiles.stringSubstrReference.files
  and .profiles.activationImmediate.files >= 2 and .profiles.activationImmediate.variants == 2 * .profiles.activationImmediate.files
  and .profiles.asyncActivation.files >= 3 and .profiles.asyncActivation.variants == 2 * .profiles.asyncActivation.files
  and .profiles.asyncActivationSloppy.files >= 1 and .profiles.asyncActivationSloppy.variants == .profiles.asyncActivationSloppy.files
  and .profiles.asyncActivationHelper.files >= 1 and .profiles.asyncActivationHelper.variants == .profiles.asyncActivationHelper.files
  and .profiles.classBoxed.files >= 4 and .profiles.classBoxed.variants == 2 * .profiles.classBoxed.files
  and .profiles.classBoxedProperties.files >= 1 and .profiles.classBoxedProperties.variants == 2 * .profiles.classBoxedProperties.files
  and .profiles.stringExotic.files >= 12 and .profiles.stringExotic.variants == 2 * .profiles.stringExotic.files
  and .profiles.stringExoticProperties.files >= 1 and .profiles.stringExoticProperties.variants == 2 * .profiles.stringExoticProperties.files
  and .profiles.stringExoticPower.files >= 2 and .profiles.stringExoticPower.variants == 2 * .profiles.stringExoticPower.files
  and .profiles.generatorInit.files >= 4 and .profiles.generatorInit.variants == 2 * .profiles.generatorInit.files
  and .profiles.generatorFallback.files >= 1 and .profiles.generatorFallback.variants == 2 * .profiles.generatorFallback.files
  and .profiles.generatorRealm.files >= 1 and .profiles.generatorRealm.variants == 2 * .profiles.generatorRealm.files
  and .profiles.stringRoundMV.files >= 4 and .profiles.stringRoundMV.variants == 2 * .profiles.stringRoundMV.files
  and .profiles.stringVisit.files >= 4 and .profiles.stringVisit.variants == 2 * .profiles.stringVisit.files
  and .profiles.completionDeclarations.files >= 8 and .profiles.completionDeclarations.variants == 2 * .profiles.completionDeclarations.files
  and .profiles.stringPrimitiveGuard.files >= 2 and .profiles.stringPrimitiveGuard.variants == 2 * .profiles.stringPrimitiveGuard.files
  and .profiles.numberFormat.files >= 37 and .profiles.numberFormat.variants == 2 * .profiles.numberFormat.files
  and .profiles.temporalProperty.files >= 397 and .profiles.temporalProperty.variants == 2 * .profiles.temporalProperty.files
  and .profiles.temporalConstructor.files >= 123 and .profiles.temporalConstructor.variants == 2 * .profiles.temporalConstructor.files
  and .profiles.completionFlow.files >= 65 and .profiles.completionFlow.variants == 2 * .profiles.completionFlow.files
  and .profiles.completionFlowSloppy.files >= 2 and .profiles.completionFlowSloppy.variants == .profiles.completionFlowSloppy.files
  and .profiles.keyedBrand.files >= 187 and .profiles.keyedBrand.variants == 2 * .profiles.keyedBrand.files
  and .profiles.stringCreation.files >= 17 and .profiles.stringCreation.variants == 2 * .profiles.stringCreation.files
  and .profiles.temporalGetter.files >= 99 and .profiles.temporalGetter.variants == 2 * .profiles.temporalGetter.files
  and .profiles.completionUsingDraft.files >= 1 and .profiles.completionUsingDraft.variants == 2 * .profiles.completionUsingDraft.files
  and .profiles.stringMutation.files >= 7 and .profiles.stringMutation.variants == 2 * .profiles.stringMutation.files
  and .profiles.temporalSurface.files >= 28 and .profiles.temporalSurface.variants == 2 * .profiles.temporalSurface.files
  and .profiles.stringSurface.files >= 8 and .profiles.stringSurface.variants == 2 * .profiles.stringSurface.files
  and .profiles.stringSurfaceHelper.files >= 5 and .profiles.stringSurfaceHelper.variants == 2 * .profiles.stringSurfaceHelper.files
  and .profiles.forOfAbrupt.files >= 23 and .profiles.forOfAbrupt.variants == 2 * .profiles.forOfAbrupt.files
  and .profiles.keyedTable.files >= 104 and .profiles.keyedTable.variants == 2 * .profiles.keyedTable.files
  and .profiles.temporalBuiltin.files >= 129 and .profiles.temporalBuiltin.variants == 2 * .profiles.temporalBuiltin.files
  and .profiles.keyedIterator.files >= 16 and .profiles.keyedIterator.variants == 2 * .profiles.keyedIterator.files
  and .profiles.stringGate.files >= 4 and .profiles.stringGate.variants == 2 * .profiles.stringGate.files
  and .profiles.stringIntrinsic.files >= 1 and .profiles.stringIntrinsic.variants == 2 * .profiles.stringIntrinsic.files
  and .profiles.forOfClose.files >= 17 and .profiles.forOfClose.variants == 2 * .profiles.forOfClose.files
  and .profiles.forOfResult.files >= 8 and .profiles.forOfResult.variants == 2 * .profiles.forOfResult.files
  and .profiles.stringHint.files >= 4 and .profiles.stringHint.variants == 2 * .profiles.stringHint.files
  and .profiles.temporalBrand.files >= 201 and .profiles.temporalBrand.variants == 2 * .profiles.temporalBrand.files
  and .profiles.forOfSuspend.files >= 8 and .profiles.forOfSuspend.variants == 2 * .profiles.forOfSuspend.files
  and .profiles.stringOverride.files >= 3 and .profiles.stringOverride.variants == 2 * .profiles.stringOverride.files
  and .profiles.stringCustom.files >= 4 and .profiles.stringCustom.variants == 2 * .profiles.stringCustom.files
  and .profiles.keyedEach.files >= 27 and .profiles.keyedEach.variants == 2 * .profiles.keyedEach.files
  and .profiles.keyedEachSloppy.files >= 2 and .profiles.keyedEachSloppy.variants == .profiles.keyedEachSloppy.files
  and .profiles.keyedEachStrict.files >= 2 and .profiles.keyedEachStrict.variants == .profiles.keyedEachStrict.files
  and .profiles.stringWith.files >= 1 and .profiles.stringWith.variants == .profiles.stringWith.files
  and .profiles.stringGlobal.files >= 1 and .profiles.stringGlobal.variants == 2 * .profiles.stringGlobal.files
  and .profiles.forOfTyped.files >= 18 and .profiles.forOfTyped.variants == 2 * .profiles.forOfTyped.files
  and .profiles.stringEvalVar.files >= 1 and .profiles.stringEvalVar.variants == 2 * .profiles.stringEvalVar.files
  and .profiles.keyedRecord.files >= 56 and .profiles.keyedRecord.variants == 2 * .profiles.keyedRecord.files
  and .profiles.stringTrimBox.files >= 3 and .profiles.stringTrimBox.variants == 2 * .profiles.stringTrimBox.files
  and .profiles.forOfLive.files >= 14 and .profiles.forOfLive.variants == 2 * .profiles.forOfLive.files
  and .profiles.stringTrimJoin.files >= 1 and .profiles.stringTrimJoin.variants == 2 * .profiles.stringTrimJoin.files
  and .profiles.stringTrimTypes.files >= 2 and .profiles.stringTrimTypes.variants == 2 * .profiles.stringTrimTypes.files
  and .profiles.forOfArguments.files >= 6 and .profiles.forOfArguments.variants == .profiles.forOfArguments.files
  and .profiles.keyedCombine.files >= 18 and .profiles.keyedCombine.variants == 2 * .profiles.keyedCombine.files
  and .profiles.keyedCombineArray.files >= 41 and .profiles.keyedCombineArray.variants == 2 * .profiles.keyedCombineArray.files
  and .profiles.stringTrimCallable.files >= 1 and .profiles.stringTrimCallable.variants == 2 * .profiles.stringTrimCallable.files
  and .profiles.forOfArray.files >= 5 and .profiles.forOfArray.variants == 2 * .profiles.forOfArray.files
  and .profiles.temporalInvalid.files >= 278 and .profiles.temporalInvalid.variants == 2 * .profiles.temporalInvalid.files
  and .profiles.keyedLike.files >= 11 and .profiles.keyedLike.variants == 2 * .profiles.keyedLike.files
  and .profiles.keyedLikeArray.files >= 16 and .profiles.keyedLikeArray.variants == 2 * .profiles.keyedLikeArray.files
  and .profiles.protocolProperty.files >= 16 and .profiles.protocolProperty.variants == 2 * .profiles.protocolProperty.files
  and .profiles.protocolConstructor.files >= 6 and .profiles.protocolConstructor.variants == 2 * .profiles.protocolConstructor.files
  and .profiles.stringIteration.files >= 2 and .profiles.stringIteration.variants == 2 * .profiles.stringIteration.files
  and .profiles.forOfScope.files >= 13 and .profiles.forOfScope.variants == 2 * .profiles.forOfScope.files
  and .profiles.forOfScopeSloppy.files >= 3 and .profiles.forOfScopeSloppy.variants == .profiles.forOfScopeSloppy.files
  and .profiles.forOfScopeEval.files >= 1 and .profiles.forOfScopeEval.variants == .profiles.forOfScopeEval.files
  and .profiles.keyedEffects.files >= 2 and .profiles.keyedEffects.variants == 2 * .profiles.keyedEffects.files
  and .profiles.keyedEffectsArray.files >= 14 and .profiles.keyedEffectsArray.variants == 2 * .profiles.keyedEffectsArray.files
  and .profiles.stringIterationError.files >= 1 and .profiles.stringIterationError.variants == 2 * .profiles.stringIterationError.files
  and .profiles.forOfValues.files >= 6 and .profiles.forOfValues.variants == 2 * .profiles.forOfValues.files
  and .profiles.iteratorBrand.files >= 3 and .profiles.iteratorBrand.variants == 2 * .profiles.iteratorBrand.files
  and .profiles.iteratorProperty.files >= 7 and .profiles.iteratorProperty.variants == 2 * .profiles.iteratorProperty.files
  and .profiles.iteratorLineage.files >= 2 and .profiles.iteratorLineage.variants == 2 * .profiles.iteratorLineage.files
  and .profiles.forOfAssign.files >= 7 and .profiles.forOfAssign.variants == 2 * .profiles.forOfAssign.files
  and .profiles.keyedConstructor.files >= 22 and .profiles.keyedConstructor.variants == 2 * .profiles.keyedConstructor.files
  and .profiles.arrayIteratorTag.files >= 2 and .profiles.arrayIteratorTag.variants == 2 * .profiles.arrayIteratorTag.files
  and .profiles.arrayIteratorProperty.files >= 1 and .profiles.arrayIteratorProperty.variants == 2 * .profiles.arrayIteratorProperty.files
  and .profiles.regExpWordIterator.files >= 2 and .profiles.regExpWordIterator.variants == 2 * .profiles.regExpWordIterator.files
  and .profiles.keyedAdder.files >= 21 and .profiles.keyedAdder.variants == 2 * .profiles.keyedAdder.files
  and .profiles.keyedAdderArray.files >= 2 and .profiles.keyedAdderArray.variants == 2 * .profiles.keyedAdderArray.files
  and .profiles.temporalText.files >= 68 and .profiles.temporalText.variants == 2 * .profiles.temporalText.files
  and .profiles.temporalTextHelper.files >= 76 and .profiles.temporalTextHelper.variants == 2 * .profiles.temporalTextHelper.files
  and .profiles.regExpWordFallback.files >= 1 and .profiles.regExpWordFallback.variants == 2 * .profiles.regExpWordFallback.files
  and .profiles.forOfResize.files >= 5 and .profiles.forOfResize.variants == 2 * .profiles.forOfResize.files
  and .profiles.keyedShape.files >= 8 and .profiles.keyedShape.variants == 2 * .profiles.keyedShape.files
  and .profiles.keyedShapeProperties.files >= 12 and .profiles.keyedShapeProperties.variants == 2 * .profiles.keyedShapeProperties.files
  and .profiles.keyedShapeConstructors.files >= 6 and .profiles.keyedShapeConstructors.variants == 2 * .profiles.keyedShapeConstructors.files
  and .profiles.temporalOffset.files >= 17 and .profiles.temporalOffset.variants == 2 * .profiles.temporalOffset.files
  and .profiles.temporalOffsetHelper.files >= 19 and .profiles.temporalOffsetHelper.variants == 2 * .profiles.temporalOffsetHelper.files
  and .profiles.regExpExecError.files >= 5 and .profiles.regExpExecError.variants == 2 * .profiles.regExpExecError.files
  and .profiles.forOfUsingDraft.files >= 2 and .profiles.forOfUsingDraft.variants == 2 * .profiles.forOfUsingDraft.files
  and .profiles.asyncForOfUsingDraft.files >= 1 and .profiles.asyncForOfUsingDraft.variants == 2 * .profiles.asyncForOfUsingDraft.files
  and .profiles.regExpExecReuse.files >= 1 and .profiles.regExpExecReuse.variants == 2 * .profiles.regExpExecReuse.files
  and .profiles.regExpExecArguments.files >= 1 and .profiles.regExpExecArguments.variants == 2 * .profiles.regExpExecArguments.files
  and .profiles.regExpMatchReject.files >= 3 and .profiles.regExpMatchReject.variants == 2 * .profiles.regExpMatchReject.files
  and .profiles.keyedGroup.files >= 18 and .profiles.keyedGroup.variants == 2 * .profiles.keyedGroup.files
  and .profiles.keyedGroupArray.files >= 10 and .profiles.keyedGroupArray.variants == 2 * .profiles.keyedGroupArray.files
  and .profiles.keyedGroupStrict.files >= 2 and .profiles.keyedGroupStrict.variants == .profiles.keyedGroupStrict.files
  and .profiles.asyncInterleaved.files >= 3 and .profiles.asyncInterleaved.variants == 2 * .profiles.asyncInterleaved.files
  and .profiles.temporalLimits.files >= 24 and .profiles.temporalLimits.variants == 2 * .profiles.temporalLimits.files
  and .profiles.regExpMatchError.files >= 9 and .profiles.regExpMatchError.variants == 2 * .profiles.regExpMatchError.files
  and .profiles.regExpMatchPoison.files >= 2 and .profiles.regExpMatchPoison.variants == 2 * .profiles.regExpMatchPoison.files
  and .profiles.keyedValid.files >= 2 and .profiles.keyedValid.variants == 2 * .profiles.keyedValid.files
  and .profiles.keyedValidNaN.files >= 2 and .profiles.keyedValidNaN.variants == 2 * .profiles.keyedValidNaN.files
  and .profiles.asyncOptionalAwait.files >= 1 and .profiles.asyncOptionalAwait.variants == 2 * .profiles.asyncOptionalAwait.files
  and .profiles.temporalWall.files >= 1 and .profiles.temporalWall.variants == 2 * .profiles.temporalWall.files
  and .profiles.regExpMatchIterator.files >= 5 and .profiles.regExpMatchIterator.variants == 2 * .profiles.regExpMatchIterator.files
  and .profiles.keyedInsert.files >= 19 and .profiles.keyedInsert.variants == 2 * .profiles.keyedInsert.files
  and .profiles.keyedInsertProperties.files >= 8 and .profiles.keyedInsertProperties.variants == 2 * .profiles.keyedInsertProperties.files
  and .profiles.keyedInsertConstructors.files >= 4 and .profiles.keyedInsertConstructors.variants == 2 * .profiles.keyedInsertConstructors.files
  and .profiles.usingLookaheadDraft.files >= 6 and .profiles.usingLookaheadDraft.variants == 2 * .profiles.usingLookaheadDraft.files
  and .profiles.regExpMatchSnapshot.files >= 2 and .profiles.regExpMatchSnapshot.variants == 2 * .profiles.regExpMatchSnapshot.files
  and .profiles.temporalOptions.files >= 75 and .profiles.temporalOptions.variants == 2 * .profiles.temporalOptions.files
  and .profiles.optionalLoop.files >= 5 and .profiles.optionalLoop.variants == 2 * .profiles.optionalLoop.files
  and .profiles.regExpMatchOrder.files >= 1 and .profiles.regExpMatchOrder.variants == 2 * .profiles.regExpMatchOrder.files
  and .profiles.keyedRequest.files >= 33 and .profiles.keyedRequest.variants == 2 * .profiles.keyedRequest.files
  and .profiles.keyedRequestStrict.files >= 2 and .profiles.keyedRequestStrict.variants == .profiles.keyedRequestStrict.files
  and .profiles.forInOrder.files >= 5 and .profiles.forInOrder.variants == 2 * .profiles.forInOrder.files
  and .profiles.regExpCursor.files >= 10 and .profiles.regExpCursor.variants == 2 * .profiles.regExpCursor.files
  and .profiles.keyedExtras.files >= 3 and .profiles.keyedExtras.variants == 2 * .profiles.keyedExtras.files
  and .profiles.keyedExtrasArray.files >= 1 and .profiles.keyedExtrasArray.variants == 2 * .profiles.keyedExtrasArray.files
  and .profiles.keyedExtrasDynamic.files >= 2 and .profiles.keyedExtrasDynamic.variants == 2 * .profiles.keyedExtrasDynamic.files
  and .profiles.regExpCount.files >= 4 and .profiles.regExpCount.variants == 2 * .profiles.regExpCount.files
  and .profiles.forInScope.files >= 10 and .profiles.forInScope.variants == 2 * .profiles.forInScope.files
  and .profiles.forInScopeEval.files >= 1 and .profiles.forInScopeEval.variants == .profiles.forInScopeEval.files
  and .profiles.temporalTypes.files >= 48 and .profiles.temporalTypes.variants == 2 * .profiles.temporalTypes.files
  and .profiles.regExpArray.files >= 138 and .profiles.regExpArray.variants == 2 * .profiles.regExpArray.files
  and .profiles.regExpCompare.files >= 18 and .profiles.regExpCompare.variants == 2 * .profiles.regExpCompare.files
  and .profiles.forInHead.files >= 8 and .profiles.forInHead.variants == 2 * .profiles.forInHead.files
  and .profiles.forInHeadSloppy.files >= 5 and .profiles.forInHeadSloppy.variants == .profiles.forInHeadSloppy.files;

def classesAndIterators:
  .profiles.classNative.files >= 4 and .profiles.classNative.variants == 2 * .profiles.classNative.files
  and .profiles.classNativeTyped.files >= 2 and .profiles.classNativeTyped.variants == 2 * .profiles.classNativeTyped.files
  and .profiles.forInReturn.files >= 4 and .profiles.forInReturn.variants == 2 * .profiles.forInReturn.files
  and .profiles.regExpBorrow.files >= 20 and .profiles.regExpBorrow.variants == 2 * .profiles.regExpBorrow.files
  and .profiles.classBound.files >= 1 and .profiles.classBound.variants == 2 * .profiles.classBound.files
  and .profiles.forInGuard.files >= 4 and .profiles.forInGuard.variants == 2 * .profiles.forInGuard.files
  and .profiles.regExpCollect.files >= 4 and .profiles.regExpCollect.variants == 2 * .profiles.regExpCollect.files
  and .profiles.classRegExp.files >= 1 and .profiles.classRegExp.variants == 2 * .profiles.classRegExp.files
  and .profiles.classRegExpProperties.files >= 1 and .profiles.classRegExpProperties.variants == 2 * .profiles.classRegExpProperties.files
  and .profiles.regExpOffset.files >= 3 and .profiles.regExpOffset.variants == 2 * .profiles.regExpOffset.files
  and .profiles.forInEval.files >= 4 and .profiles.forInEval.variants == 2 * .profiles.forInEval.files
  and .profiles.regExpArrayTail.files >= 2 and .profiles.regExpArrayTail.variants == 2 * .profiles.regExpArrayTail.files
  and .profiles.regExpThrow.files >= 5 and .profiles.regExpThrow.variants == 2 * .profiles.regExpThrow.files
  and .profiles.weakLife.files >= 33 and .profiles.weakLife.variants == 2 * .profiles.weakLife.files
  and .profiles.temporalInfinity.files >= 31 and .profiles.temporalInfinity.variants == 2 * .profiles.temporalInfinity.files
  and .profiles.forInAccumulate.files >= 6 and .profiles.forInAccumulate.variants == 2 * .profiles.forInAccumulate.files
  and .profiles.regExpQuery.files >= 6 and .profiles.regExpQuery.variants == 2 * .profiles.regExpQuery.files
  and .profiles.weakTarget.files >= 6 and .profiles.weakTarget.variants == 2 * .profiles.weakTarget.files
  and .profiles.weakConstruct.files >= 3 and .profiles.weakConstruct.variants == 2 * .profiles.weakConstruct.files
  and .profiles.weakFresh.files >= 3 and .profiles.weakFresh.variants == 2 * .profiles.weakFresh.files
  and .profiles.regExpCustom.files >= 12 and .profiles.regExpCustom.variants == 2 * .profiles.regExpCustom.files
  and .profiles.classicFor.files >= 21 and .profiles.classicFor.variants == 2 * .profiles.classicFor.files
  and .profiles.temporalCalendar.files >= 88 and .profiles.temporalCalendar.variants == 2 * .profiles.temporalCalendar.files
  and .profiles.regExpMatches.files >= 6 and .profiles.regExpMatches.variants == 2 * .profiles.regExpMatches.files
  and .profiles.regExpNamed.files >= 15 and .profiles.regExpNamed.variants == 2 * .profiles.regExpNamed.files
  and .profiles.classicForLabel.files >= 8 and .profiles.classicForLabel.variants == 2 * .profiles.classicForLabel.files
  and .profiles.regExpItems.files >= 7 and .profiles.regExpItems.variants == 2 * .profiles.regExpItems.files
  and .profiles.iteratorPlan.files >= 88 and .profiles.iteratorPlan.variants == 2 * .profiles.iteratorPlan.files
  and .profiles.classicForTrap.files >= 6 and .profiles.classicForTrap.variants == 2 * .profiles.classicForTrap.files
  and .profiles.regExpAttributes.files >= 9 and .profiles.regExpAttributes.variants == 2 * .profiles.regExpAttributes.files
  and .profiles.temporalNumeric.files >= 26 and .profiles.temporalNumeric.variants == 2 * .profiles.temporalNumeric.files
  and .profiles.classicForDeep.files >= 2 and .profiles.classicForDeep.variants == 2 * .profiles.classicForDeep.files
  and .profiles.classicForDeepSloppy.files >= 2 and .profiles.classicForDeepSloppy.variants == .profiles.classicForDeepSloppy.files
  and .profiles.regExpZero.files >= 5 and .profiles.regExpZero.variants == 2 * .profiles.regExpZero.files
  and .profiles.iteratorGuard.files >= 40 and .profiles.iteratorGuard.variants == 2 * .profiles.iteratorGuard.files
  and .profiles.iteratorGuardArray.files >= 8 and .profiles.iteratorGuardArray.variants == 2 * .profiles.iteratorGuardArray.files
  and .profiles.regExpInvocation.files >= 2 and .profiles.regExpInvocation.variants == 2 * .profiles.regExpInvocation.files
  and .profiles.classicForUpdate.files >= 5 and .profiles.classicForUpdate.variants == 2 * .profiles.classicForUpdate.files
  and .profiles.regExpGlobal.files >= 1 and .profiles.regExpGlobal.variants == 2 * .profiles.regExpGlobal.files
  and .profiles.classicForEmpty.files >= 2 and .profiles.classicForEmpty.variants == 2 * .profiles.classicForEmpty.files
  and .profiles.classicForEval.files >= 2 and .profiles.classicForEval.variants == 2 * .profiles.classicForEval.files
  and ([.differences.proofs[] | select(.profile == "iteratorResume")] | length) == 12
  and .regExpBuffers == {"node":"v26.15.1","files":8,"observations":16,"probes":40,"unsupported":32}
  and .legacyRegExp == {"node":"v26.15.1","files":26,"observations":52,"records":788,"differences":588}
  and .dateReentry == {"node":"v26.15.1","files":6,"observations":12}
  and .iteratorReentry == {"node":"v26.15.1","files":12,"observations":24}
  and .profiles.iteratorResume.files >= 17 and .profiles.iteratorResume.variants == 2 * .profiles.iteratorResume.files
  and .profiles.regExpFlagError.files >= 4 and .profiles.regExpFlagError.variants == 2 * .profiles.regExpFlagError.files
  and .profiles.classicForInEval.files >= 1 and .profiles.classicForInEval.variants == 2 * .profiles.classicForInEval.files
  and .profiles.classicForCells.files >= 4 and .profiles.classicForCells.variants == 2 * .profiles.classicForCells.files
  and .profiles.iteratorTrace.files >= 51 and .profiles.iteratorTrace.variants == 2 * .profiles.iteratorTrace.files
  and .profiles.regExpSubstitution.files >= 16 and .profiles.regExpSubstitution.variants == 2 * .profiles.regExpSubstitution.files
  and .profiles.classicForCellsEval.files >= 2 and .profiles.classicForCellsEval.variants == .profiles.classicForCellsEval.files
  and .profiles.temporalWrong.files >= 31 and .profiles.temporalWrong.variants == 2 * .profiles.temporalWrong.files
  and .profiles.classicForCount.files >= 3 and .profiles.classicForCount.variants == 2 * .profiles.classicForCount.files
  and .profiles.regExpGlobalPrint.files >= 1 and .profiles.regExpGlobalPrint.variants == 2 * .profiles.regExpGlobalPrint.files
  and .profiles.regExpReplaceState.files >= 10 and .profiles.regExpReplaceState.variants == 2 * .profiles.regExpReplaceState.files
  and .profiles.regExpResult.files >= 17 and .profiles.regExpResult.variants == 2 * .profiles.regExpResult.files
  and .profiles.classicForContinue.files >= 2 and .profiles.classicForContinue.variants == 2 * .profiles.classicForContinue.files
  and .profiles.iteratorStream.files >= 65 and .profiles.iteratorStream.variants == 2 * .profiles.iteratorStream.files
  and .profiles.iteratorStreamArray.files >= 4 and .profiles.iteratorStreamArray.variants == 2 * .profiles.iteratorStreamArray.files
  and .profiles.classicForLet.files >= 5 and .profiles.classicForLet.variants == .profiles.classicForLet.files
  and .profiles.regExpSeries.files >= 4 and .profiles.regExpSeries.variants == 2 * .profiles.regExpSeries.files
  and .profiles.iteratorArguments.files >= 10 and .profiles.iteratorArguments.variants == 2 * .profiles.iteratorArguments.files
  and .profiles.temporalRecord.files >= 40 and .profiles.temporalRecord.variants == 2 * .profiles.temporalRecord.files
  and .profiles.temporalRecordHelper.files >= 48 and .profiles.temporalRecordHelper.variants == 2 * .profiles.temporalRecordHelper.files
  and .profiles.regExpCallback.files >= 4 and .profiles.regExpCallback.variants == 2 * .profiles.regExpCallback.files
  and .profiles.whileGuard.files >= 10 and .profiles.whileGuard.variants == 2 * .profiles.whileGuard.files
  and .profiles.regExpArguments.files >= 2 and .profiles.regExpArguments.variants == 2 * .profiles.regExpArguments.files
  and .profiles.whileAbrupt.files >= 6 and .profiles.whileAbrupt.variants == 2 * .profiles.whileAbrupt.files
  and .profiles.regExpThisStrict.files >= 1 and .profiles.regExpThisStrict.variants == .profiles.regExpThisStrict.files
  and .profiles.regExpThisSloppy.files >= 1 and .profiles.regExpThisSloppy.variants == .profiles.regExpThisSloppy.files
  and .profiles.iteratorAccess.files >= 19 and .profiles.iteratorAccess.variants == 2 * .profiles.iteratorAccess.files
  and .profiles.iteratorAccessArray.files >= 3 and .profiles.iteratorAccessArray.variants == 2 * .profiles.iteratorAccessArray.files
  and .profiles.regExpGroups.files >= 1 and .profiles.regExpGroups.variants == 2 * .profiles.regExpGroups.files
  and .profiles.whileLabel.files >= 8 and .profiles.whileLabel.variants == 2 * .profiles.whileLabel.files
  and .profiles.iteratorShape.files >= 31 and .profiles.iteratorShape.variants == 2 * .profiles.iteratorShape.files
  and .profiles.regExpHint.files >= 1 and .profiles.regExpHint.variants == 2 * .profiles.regExpHint.files
  and .profiles.whileEval.files >= 8 and .profiles.whileEval.variants == 2 * .profiles.whileEval.files
  and .profiles.temporalRound.files >= 18 and .profiles.temporalRound.variants == 2 * .profiles.temporalRound.files
  and .profiles.temporalRoundHelper.files >= 18 and .profiles.temporalRoundHelper.variants == 2 * .profiles.temporalRoundHelper.files
  and .profiles.regExpParts.files >= 11 and .profiles.regExpParts.variants == 2 * .profiles.regExpParts.files
  and .profiles.throwValue.files >= 15 and .profiles.throwValue.variants == 2 * .profiles.throwValue.files
  and .profiles.iteratorProps.files >= 6 and .profiles.iteratorProps.variants == 2 * .profiles.iteratorProps.files
  and .profiles.iteratorMetadata.files >= 4 and .profiles.iteratorMetadata.variants == 2 * .profiles.iteratorMetadata.files
  and .profiles.iteratorDispose.files >= 3 and .profiles.iteratorDispose.variants == 2 * .profiles.iteratorDispose.files
  and .profiles.iteratorDisposeMetadata.files >= 3 and .profiles.iteratorDisposeMetadata.variants == 2 * .profiles.iteratorDisposeMetadata.files
  and .profiles.regExpSplitEarly.files >= 4 and .profiles.regExpSplitEarly.variants == 2 * .profiles.regExpSplitEarly.files
  and .profiles.temporalUnitOrder.files >= 12 and .profiles.temporalUnitOrder.variants == 2 * .profiles.temporalUnitOrder.files
  and .profiles.temporalResolution.files >= 24 and .profiles.temporalResolution.variants == 2 * .profiles.temporalResolution.files
  and .profiles.temporalWide.files >= 6 and .profiles.temporalWide.variants == 2 * .profiles.temporalWide.files
  and .profiles.temporalCoercion.files >= 12 and .profiles.temporalCoercion.variants == 2 * .profiles.temporalCoercion.files
  and .profiles.temporalCarry.files >= 12 and .profiles.temporalCarry.variants == 2 * .profiles.temporalCarry.files
  and .profiles.temporalAligned.files >= 8 and .profiles.temporalAligned.variants == 2 * .profiles.temporalAligned.files
  and .profiles.temporalSlot.files >= 25 and .profiles.temporalSlot.variants == 2 * .profiles.temporalSlot.files
  and .profiles.temporalLeap.files >= 16 and .profiles.temporalLeap.variants == 2 * .profiles.temporalLeap.files
  and .profiles.temporalLeapHelper.files >= 16 and .profiles.temporalLeapHelper.variants == 2 * .profiles.temporalLeapHelper.files
  and .profiles.temporalFast.files >= 16 and .profiles.temporalFast.variants == 2 * .profiles.temporalFast.files
  and .profiles.temporalEpoch.files >= 10 and .profiles.temporalEpoch.variants == 2 * .profiles.temporalEpoch.files
  and .profiles.temporalEpochHelper.files >= 16 and .profiles.temporalEpochHelper.variants == 2 * .profiles.temporalEpochHelper.files
  and .profiles.temporalDisplay.files >= 15 and .profiles.temporalDisplay.variants == 2 * .profiles.temporalDisplay.files
  and .profiles.temporalDisplayHelper.files >= 4 and .profiles.temporalDisplayHelper.variants == 2 * .profiles.temporalDisplayHelper.files
  and .profiles.temporalOptional.files >= 26 and .profiles.temporalOptional.variants == 2 * .profiles.temporalOptional.files
  and .profiles.temporalOptionalHelper.files >= 9 and .profiles.temporalOptionalHelper.variants == 2 * .profiles.temporalOptionalHelper.files
  and .profiles.temporalTarget.files >= 10 and .profiles.temporalTarget.variants == 2 * .profiles.temporalTarget.files
  and .profiles.temporalTargetHelper.files >= 6 and .profiles.temporalTargetHelper.variants == 2 * .profiles.temporalTargetHelper.files
  and .profiles.temporalTimeRetry.files >= 4 and .profiles.temporalTimeRetry.variants == 2 * .profiles.temporalTimeRetry.files
  and .profiles.temporalTimeRetryHelper.files >= 5 and .profiles.temporalTimeRetryHelper.variants == 2 * .profiles.temporalTimeRetryHelper.files
  and .profiles.temporalTransfer.files >= 37 and .profiles.temporalTransfer.variants == 2 * .profiles.temporalTransfer.files
  and .profiles.temporalZoneBag.files >= 30 and .profiles.temporalZoneBag.variants == 2 * .profiles.temporalZoneBag.files
  and .profiles.temporalTimeDesignator.files >= 13 and .profiles.temporalTimeDesignator.variants == 2 * .profiles.temporalTimeDesignator.files
  and .profiles.temporalTimeDesignatorHelper.files >= 5 and .profiles.temporalTimeDesignatorHelper.variants == 2 * .profiles.temporalTimeDesignatorHelper.files
  and .profiles.temporalCalendarInput.files >= 43 and .profiles.temporalCalendarInput.variants == 2 * .profiles.temporalCalendarInput.files
  and .profiles.temporalCalendarClock.files >= 3 and .profiles.temporalCalendarClock.variants == 2 * .profiles.temporalCalendarClock.files
  and .profiles.temporalValueOf.files >= 8 and .profiles.temporalValueOf.variants == 2 * .profiles.temporalValueOf.files
  and .profiles.temporalJsonRender.files >= 17 and .profiles.temporalJsonRender.variants == 2 * .profiles.temporalJsonRender.files
  and .profiles.temporalStringPrecision.files >= 83 and .profiles.temporalStringPrecision.variants == 2 * .profiles.temporalStringPrecision.files
  and .profiles.temporalCalendarRender.files >= 30 and .profiles.temporalCalendarRender.variants == 2 * .profiles.temporalCalendarRender.files
  and .profiles.temporalLocaleFormat.files >= 29 and .profiles.temporalLocaleFormat.variants == 2 * .profiles.temporalLocaleFormat.files
  and .profiles.temporalPrimitiveOptions.files >= 17 and .profiles.temporalPrimitiveOptions.variants == 2 * .profiles.temporalPrimitiveOptions.files
  and .profiles.temporalRejectStrings.files >= 9 and .profiles.temporalRejectStrings.variants == 2 * .profiles.temporalRejectStrings.files
  and .profiles.temporalRejectText.files >= 9 and .profiles.temporalRejectText.variants == 2 * .profiles.temporalRejectText.files
  and .profiles.temporalFractionalDigits.files >= 29 and .profiles.temporalFractionalDigits.variants == 2 * .profiles.temporalFractionalDigits.files
  and .profiles.temporalDisplayTable.files >= 16 and .profiles.temporalDisplayTable.variants == 2 * .profiles.temporalDisplayTable.files
  and .profiles.temporalBagEvents.files >= 14 and .profiles.temporalBagEvents.variants == 2 * .profiles.temporalBagEvents.files
  and .profiles.temporalDisplayEvents.files >= 8 and .profiles.temporalDisplayEvents.variants == 2 * .profiles.temporalDisplayEvents.files
  and .profiles.temporalFieldEvents.files >= 12 and .profiles.temporalFieldEvents.variants == 2 * .profiles.temporalFieldEvents.files
  and .profiles.temporalDurationEvents.files >= 2 and .profiles.temporalDurationEvents.variants == 2 * .profiles.temporalDurationEvents.files
  and .profiles.temporalDifferenceEvents.files >= 12 and .profiles.temporalDifferenceEvents.variants == 2 * .profiles.temporalDifferenceEvents.files
  and .profiles.temporalComposeEvents.files >= 7 and .profiles.temporalComposeEvents.variants == 2 * .profiles.temporalComposeEvents.files
  and .profiles.temporalZonedEvents.files >= 4 and .profiles.temporalZonedEvents.variants == 2 * .profiles.temporalZonedEvents.files
  and .profiles.temporalConstructorEvents.files >= 1 and .profiles.temporalConstructorEvents.variants == 2 * .profiles.temporalConstructorEvents.files
  and .profiles.temporalDurationTables.files >= 4 and .profiles.temporalDurationTables.variants == 2 * .profiles.temporalDurationTables.files
  and .profiles.temporalDurationTablesHelper.files >= 8 and .profiles.temporalDurationTablesHelper.variants == 2 * .profiles.temporalDurationTablesHelper.files
  and .profiles.temporalRoundUnits.files >= 10 and .profiles.temporalRoundUnits.variants == 2 * .profiles.temporalRoundUnits.files
  and .profiles.temporalShorthand.files >= 6 and .profiles.temporalShorthand.variants == 2 * .profiles.temporalShorthand.files
  and .profiles.temporalStepRound.files >= 9 and .profiles.temporalStepRound.variants == 2 * .profiles.temporalStepRound.files
  and .profiles.temporalStepRoundHelper.files >= 16 and .profiles.temporalStepRoundHelper.variants == 2 * .profiles.temporalStepRoundHelper.files
  and .profiles.temporalCalendarMismatch.files >= 6 and .profiles.temporalCalendarMismatch.variants == 2 * .profiles.temporalCalendarMismatch.files
  and .profiles.temporalWeekFields.files >= 6 and .profiles.temporalWeekFields.variants == 2 * .profiles.temporalWeekFields.files
  and .profiles.temporalIntlCalendar.files >= 11 and .profiles.temporalIntlCalendar.variants == 2 * .profiles.temporalIntlCalendar.files
  and .profiles.temporalStyleCheck.files >= 11 and .profiles.temporalStyleCheck.variants == 2 * .profiles.temporalStyleCheck.files
  and .profiles.temporalCalendarFallback.files == 5 and .profiles.temporalCalendarFallback.variants == 2 * .profiles.temporalCalendarFallback.files
  and .profiles.temporalLunarDelta.files >= 16 and .profiles.temporalLunarDelta.variants == 2 * .profiles.temporalLunarDelta.files
  and .profiles.temporalLunarUpdate.files >= 8 and .profiles.temporalLunarUpdate.variants == 2 * .profiles.temporalLunarUpdate.files
  and .profiles.temporalLunarReverse.files >= 2 and .profiles.temporalLunarReverse.variants == 2 * .profiles.temporalLunarReverse.files
  and .profiles.temporalLunarPair.files >= 8 and .profiles.temporalLunarPair.variants == 2 * .profiles.temporalLunarPair.files
  and .profiles.temporalMonthBound.files >= 14 and .profiles.temporalMonthBound.variants == 2 * .profiles.temporalMonthBound.files
  and .profiles.temporalMonthReference.files >= 4 and .profiles.temporalMonthReference.variants == 2 * .profiles.temporalMonthReference.files
  and .profiles.temporalMonthCap.files >= 16 and .profiles.temporalMonthCap.variants == 2 * .profiles.temporalMonthCap.files
  and .profiles.temporalMonthExclusion.files >= 5 and .profiles.temporalMonthExclusion.variants == 2 * .profiles.temporalMonthExclusion.files
  and .profiles.temporalEraValidation.files == 11 and .profiles.temporalEraValidation.variants == 2 * .profiles.temporalEraValidation.files
  and .profiles.temporalInlineOptions.files >= 6 and .profiles.temporalInlineOptions.variants == 2 * .profiles.temporalInlineOptions.files
  and .profiles.temporalInlineOptionsHelper.files >= 13 and .profiles.temporalInlineOptionsHelper.variants == 2 * .profiles.temporalInlineOptionsHelper.files
  and .profiles.temporalOverflowRead.files >= 11 and .profiles.temporalOverflowRead.variants == 2 * .profiles.temporalOverflowRead.files
  and .profiles.temporalConstructorInfinity.files >= 12 and .profiles.temporalConstructorInfinity.variants == 2 * .profiles.temporalConstructorInfinity.files
  and .profiles.temporalShiftError.files >= 8 and .profiles.temporalShiftError.variants == 2 * .profiles.temporalShiftError.files
  and .profiles.temporalDisplayPlural.files >= 5 and .profiles.temporalDisplayPlural.variants == 2 * .profiles.temporalDisplayPlural.files
  and .profiles.temporalDisplayUnits.files >= 5 and .profiles.temporalDisplayUnits.variants == 2 * .profiles.temporalDisplayUnits.files
  and .profiles.temporalDisplayRound.files >= 10 and .profiles.temporalDisplayRound.variants == 2 * .profiles.temporalDisplayRound.files
  and .profiles.temporalDisplayCoercion.files >= 5 and .profiles.temporalDisplayCoercion.variants == 2 * .profiles.temporalDisplayCoercion.files
  and .profiles.temporalNudgeLimit.files >= 6 and .profiles.temporalNudgeLimit.variants == 2 * .profiles.temporalNudgeLimit.files
  and .profiles.temporalLargeShift.files >= 6 and .profiles.temporalLargeShift.variants == 2 * .profiles.temporalLargeShift.files
  and .profiles.temporalShiftSeries.files >= 36 and .profiles.temporalShiftSeries.variants == 2 * .profiles.temporalShiftSeries.files
  and .profiles.temporalSpanSeries.files >= 48 and .profiles.temporalSpanSeries.variants == 2 * .profiles.temporalSpanSeries.files
  and .profiles.temporalRelativeRound.files >= 9 and .profiles.temporalRelativeRound.variants == 2 * .profiles.temporalRelativeRound.files
  and .profiles.temporalHalfPoint.files >= 8 and .profiles.temporalHalfPoint.variants == 2 * .profiles.temporalHalfPoint.files
  and .profiles.temporalRelativeReject.files >= 15 and .profiles.temporalRelativeReject.variants == 2 * .profiles.temporalRelativeReject.files
  and .profiles.temporalRelativeZone.files >= 12 and .profiles.temporalRelativeZone.variants == 2 * .profiles.temporalRelativeZone.files
  and .profiles.temporalZoneTypes.files >= 14 and .profiles.temporalZoneTypes.variants == 2 * .profiles.temporalZoneTypes.files
  and .profiles.temporalOffsetTypes.files >= 8 and .profiles.temporalOffsetTypes.variants == 2 * .profiles.temporalOffsetTypes.files
  and .profiles.temporalOffsetMismatch.files >= 11 and .profiles.temporalOffsetMismatch.variants == 2 * .profiles.temporalOffsetMismatch.files
  and .profiles.temporalStringSeries.files >= 20 and .profiles.temporalStringSeries.variants == 2 * .profiles.temporalStringSeries.files
  and .profiles.temporalStringSeriesHelper.files >= 10 and .profiles.temporalStringSeriesHelper.variants == 2 * .profiles.temporalStringSeriesHelper.files
  and .profiles.temporalRoundGuard.files >= 14 and .profiles.temporalRoundGuard.variants == 2 * .profiles.temporalRoundGuard.files
  and .profiles.temporalRelations.files >= 22 and .profiles.temporalRelations.variants == 2 * .profiles.temporalRelations.files
  and .profiles.temporalNewRequired.files >= 8 and .profiles.temporalNewRequired.variants == 2 * .profiles.temporalNewRequired.files
  and .profiles.temporalParameters.files >= 31 and .profiles.temporalParameters.variants == 2 * .profiles.temporalParameters.files
  and .profiles.temporalGregorian.files >= 14 and .profiles.temporalGregorian.variants == 2 * .profiles.temporalGregorian.files
  and .profiles.temporalPartial.files >= 18 and .profiles.temporalPartial.variants == 2 * .profiles.temporalPartial.files
  and .profiles.temporalPartialAccess.files >= 1 and .profiles.temporalPartialAccess.variants == 2 * .profiles.temporalPartialAccess.files
  and .profiles.temporalCalendarChange.files >= 3 and .profiles.temporalCalendarChange.variants == 2 * .profiles.temporalCalendarChange.files
  and .profiles.temporalCalendarChangeHelper.files >= 2 and .profiles.temporalCalendarChangeHelper.variants == 2 * .profiles.temporalCalendarChangeHelper.files
  and .profiles.temporalCalendarObject.files >= 3 and .profiles.temporalCalendarObject.variants == 2 * .profiles.temporalCalendarObject.files
  and .profiles.temporalZonePrototype.files >= 6 and .profiles.temporalZonePrototype.variants == 2 * .profiles.temporalZonePrototype.files
  and .profiles.temporalFieldCopy.files >= 1 and .profiles.temporalFieldCopy.variants == 2 * .profiles.temporalFieldCopy.files
  and .profiles.temporalFieldCopyHelper.files >= 11 and .profiles.temporalFieldCopyHelper.variants == 2 * .profiles.temporalFieldCopyHelper.files
  and .profiles.temporalDurationReuse.files >= 3 and .profiles.temporalDurationReuse.variants == 2 * .profiles.temporalDurationReuse.files
  and .profiles.temporalISOResolution.files == 2 and .profiles.temporalISOResolution.variants == 2 * .profiles.temporalISOResolution.files
  and .profiles.temporalMonthPriority.files >= 5 and .profiles.temporalMonthPriority.variants == 2 * .profiles.temporalMonthPriority.files
  and .profiles.temporalMonthType.files >= 4 and .profiles.temporalMonthType.variants == 2 * .profiles.temporalMonthType.files
  and .profiles.temporalCalendarCoercion.files >= 5 and .profiles.temporalCalendarCoercion.variants == 2 * .profiles.temporalCalendarCoercion.files
  and .profiles.temporalRoundCoercion.files >= 5 and .profiles.temporalRoundCoercion.variants == 2 * .profiles.temporalRoundCoercion.files
  and .profiles.temporalMonthOverflow.files >= 8 and .profiles.temporalMonthOverflow.variants == 2 * .profiles.temporalMonthOverflow.files
  and .profiles.temporalDayEdge.files >= 7 and .profiles.temporalDayEdge.variants == 2 * .profiles.temporalDayEdge.files
  and .profiles.temporalDateInstantEdge.files >= 1 and .profiles.temporalDateInstantEdge.variants == 2 * .profiles.temporalDateInstantEdge.files
  and .profiles.temporalShiftEdge.files >= 8 and .profiles.temporalShiftEdge.variants == 2 * .profiles.temporalShiftEdge.files
  and .profiles.temporalWeekGrid.files >= 11 and .profiles.temporalWeekGrid.variants == 2 * .profiles.temporalWeekGrid.files
  and .profiles.temporalMonthGrid.files >= 7 and .profiles.temporalMonthGrid.variants == 2 * .profiles.temporalMonthGrid.files
  and .profiles.temporalMonthLoop.files >= 4 and .profiles.temporalMonthLoop.variants == 2 * .profiles.temporalMonthLoop.files
  and .profiles.temporalInstantInput.files >= 8 and .profiles.temporalInstantInput.variants == 2 * .profiles.temporalInstantInput.files
  and .profiles.temporalInstantBounds.files >= 3 and .profiles.temporalInstantBounds.variants == 2 * .profiles.temporalInstantBounds.files
  and .profiles.temporalReplica.files >= 2 and .profiles.temporalReplica.variants == 2 * .profiles.temporalReplica.files
  and .profiles.temporalReplicaHelper.files >= 5 and .profiles.temporalReplicaHelper.variants == 2 * .profiles.temporalReplicaHelper.files
  and .profiles.temporalFactoryDefaults.files >= 1 and .profiles.temporalFactoryDefaults.variants == 2 * .profiles.temporalFactoryDefaults.files
  and .profiles.temporalFactoryDefaultsHelper.files >= 5 and .profiles.temporalFactoryDefaultsHelper.variants == 2 * .profiles.temporalFactoryDefaultsHelper.files
  and .profiles.temporalEarlyFields.files >= 5 and .profiles.temporalEarlyFields.variants == 2 * .profiles.temporalEarlyFields.files
  and .profiles.temporalRelativeShape.files >= 5 and .profiles.temporalRelativeShape.variants == 2 * .profiles.temporalRelativeShape.files
  and .profiles.temporalRelativeCalendar.files >= 2 and .profiles.temporalRelativeCalendar.variants == 2 * .profiles.temporalRelativeCalendar.files
  and .profiles.temporalRelativeType.files >= 2 and .profiles.temporalRelativeType.variants == 2 * .profiles.temporalRelativeType.files
  and .profiles.temporalAnchorRequired.files >= 2 and .profiles.temporalAnchorRequired.variants == 2 * .profiles.temporalAnchorRequired.files
  and .profiles.temporalDurationOrder.files >= 4 and .profiles.temporalDurationOrder.variants == 2 * .profiles.temporalDurationOrder.files
  and .profiles.temporalCalendarOrder.files >= 4 and .profiles.temporalCalendarOrder.variants == 2 * .profiles.temporalCalendarOrder.files
  and .profiles.temporalBinaryDuration.files >= 6 and .profiles.temporalBinaryDuration.variants == 2 * .profiles.temporalBinaryDuration.files
  and .profiles.temporalSubsecondShift.files >= 4 and .profiles.temporalSubsecondShift.variants == 2 * .profiles.temporalSubsecondShift.files
  and .profiles.temporalSubsecondShiftPlain.files >= 4 and .profiles.temporalSubsecondShiftPlain.variants == 2 * .profiles.temporalSubsecondShiftPlain.files
  and .profiles.temporalDurationExcess.files >= 6 and .profiles.temporalDurationExcess.variants == 2 * .profiles.temporalDurationExcess.files
  and .profiles.temporalDurationExactSum.files >= 6 and .profiles.temporalDurationExactSum.variants == 2 * .profiles.temporalDurationExactSum.files
  and .profiles.temporalDurationRoundedSum.files >= 2 and .profiles.temporalDurationRoundedSum.variants == 2 * .profiles.temporalDurationRoundedSum.files
  and .profiles.temporalCalendarSum.files >= 2 and .profiles.temporalCalendarSum.variants == 2 * .profiles.temporalCalendarSum.files
  and .profiles.temporalStringSum.files >= 2 and .profiles.temporalStringSum.variants == 2 * .profiles.temporalStringSum.files
  and .profiles.temporalDurationPeak.files >= 4 and .profiles.temporalDurationPeak.variants == 2 * .profiles.temporalDurationPeak.files
  and .profiles.temporalPrecision.files >= 8 and .profiles.temporalPrecision.variants == 2 * .profiles.temporalPrecision.files
  and .profiles.temporalPrecisionCompare.files >= 1 and .profiles.temporalPrecisionCompare.variants == 2 * .profiles.temporalPrecisionCompare.files
  and .profiles.temporalPrecisionHelper.files >= 111 and .profiles.temporalPrecisionHelper.variants == 2 * .profiles.temporalPrecisionHelper.files
  and .profiles.temporalDelta.files >= 108 and .profiles.temporalDelta.variants == 2 * .profiles.temporalDelta.files
  and .profiles.regExpSplitSpecies.files >= 5 and .profiles.regExpSplitSpecies.variants == 2 * .profiles.regExpSplitSpecies.files
  and .profiles.tryLoop.files >= 24 and .profiles.tryLoop.variants == 2 * .profiles.tryLoop.files
  and .profiles.regExpSplitCapture.files >= 3 and .profiles.regExpSplitCapture.variants == 2 * .profiles.regExpSplitCapture.files
  and .profiles.iteratorFrom.files >= 7 and .profiles.iteratorFrom.variants == 2 * .profiles.iteratorFrom.files
  and .profiles.iteratorFromArray.files >= 4 and .profiles.iteratorFromArray.variants == 2 * .profiles.iteratorFromArray.files
  and .profiles.tryFinally.files >= 3 and .profiles.tryFinally.variants == 2 * .profiles.tryFinally.files
  and .profiles.iteratorObserver.files >= 3 and .profiles.iteratorObserver.variants == 2 * .profiles.iteratorObserver.files
  and .profiles.dateBrand.files >= 52 and .profiles.dateBrand.variants == 2 * .profiles.dateBrand.files
  and .profiles.throwAlias.files >= 2 and .profiles.throwAlias.variants == 2 * .profiles.throwAlias.files
  and .profiles.regExpSplitDynamic.files >= 13 and .profiles.regExpSplitDynamic.variants == 2 * .profiles.regExpSplitDynamic.files
  and .profiles.dateGetter.files >= 36 and .profiles.dateGetter.variants == 2 * .profiles.dateGetter.files
  and .profiles.iteratorBox.files >= 3 and .profiles.iteratorBox.variants == 2 * .profiles.iteratorBox.files
  and .profiles.throwArray.files >= 3 and .profiles.throwArray.variants == 2 * .profiles.throwArray.files
  and .profiles.regExpSplitClamp.files >= 1 and .profiles.regExpSplitClamp.variants == 2 * .profiles.regExpSplitClamp.files
  and .profiles.tryForIn.files >= 4 and .profiles.tryForIn.variants == 2 * .profiles.tryForIn.files
  and .profiles.iteratorInner.files >= 4 and .profiles.iteratorInner.variants == 2 * .profiles.iteratorInner.files
  and .profiles.regExpSplitForeign.files >= 1 and .profiles.regExpSplitForeign.variants == 2 * .profiles.regExpSplitForeign.files
  and .profiles.tryFunction.files >= 3 and .profiles.tryFunction.variants == 2 * .profiles.tryFunction.files
  and .profiles.iteratorNested.files >= 6 and .profiles.iteratorNested.variants == 2 * .profiles.iteratorNested.files
  and ([.differences.proofs[] | select(.profile == "dateMutation")] | length) == 4
  and .profiles.dateMutation.files >= 28 and .profiles.dateMutation.variants == 2 * .profiles.dateMutation.files
  and .profiles.iteratorCounter.files >= 2 and .profiles.iteratorCounter.variants == 2 * .profiles.iteratorCounter.files
  and .profiles.iteratorCounterArray.files >= 1 and .profiles.iteratorCounterArray.variants == 2 * .profiles.iteratorCounterArray.files
  and .profiles.regExpUnicodeSplit.files >= 2 and .profiles.regExpUnicodeSplit.variants == 2 * .profiles.regExpUnicodeSplit.files
  and .profiles.dateSetter.files >= 33 and .profiles.dateSetter.variants == 2 * .profiles.dateSetter.files
  and .profiles.regExpUnicodeMatch.files >= 4 and .profiles.regExpUnicodeMatch.variants == 2 * .profiles.regExpUnicodeMatch.files
  and .profiles.regExpUnicodeExec.files >= 3 and .profiles.regExpUnicodeExec.variants == 2 * .profiles.regExpUnicodeExec.files
  and .profiles.iteratorLimit.files >= 1 and .profiles.iteratorLimit.variants == 2 * .profiles.iteratorLimit.files
  and .profiles.iteratorLimitArray.files >= 2 and .profiles.iteratorLimitArray.variants == 2 * .profiles.iteratorLimitArray.files
  and .profiles.tryBindings.files >= 4 and .profiles.tryBindings.variants == 2 * .profiles.tryBindings.files
  and .profiles.tryScope.files >= 5 and .profiles.tryScope.variants == 2 * .profiles.tryScope.files
  and .profiles.tryScopeEval.files >= 1 and .profiles.tryScopeEval.variants == .profiles.tryScopeEval.files
  and .profiles.dateClip.files >= 8 and .profiles.dateClip.variants == 2 * .profiles.dateClip.files
  and .profiles.tryCatch.files >= 7 and .profiles.tryCatch.variants == 2 * .profiles.tryCatch.files
  and .profiles.regExpUnicodeFlag.files >= 2 and .profiles.regExpUnicodeFlag.variants == 2 * .profiles.regExpUnicodeFlag.files
  and .profiles.throwCall.files >= 1 and .profiles.throwCall.variants == 2 * .profiles.throwCall.files
  and .profiles.dateFailure.files >= 17 and .profiles.dateFailure.variants == 2 * .profiles.dateFailure.files
  and .profiles.tryReceiver.files >= 4 and .profiles.tryReceiver.variants == .profiles.tryReceiver.files
  and .profiles.iteratorConcat.files >= 18 and .profiles.iteratorConcat.variants == 2 * .profiles.iteratorConcat.files
  and .profiles.iteratorConcatOpen.files >= 6 and .profiles.iteratorConcatOpen.variants == 2 * .profiles.iteratorConcatOpen.files
  and .profiles.tryDelete.files >= 1 and .profiles.tryDelete.variants == .profiles.tryDelete.files
  and .profiles.dateValue.files >= 17 and .profiles.dateValue.variants == 2 * .profiles.dateValue.files
  and .profiles.tryWith.files >= 1 and .profiles.tryWith.variants == .profiles.tryWith.files
  and .profiles.iteratorConcatSequence.files >= 3 and .profiles.iteratorConcatSequence.variants == 2 * .profiles.iteratorConcatSequence.files
  and .profiles.iteratorConcatArray.files >= 2 and .profiles.iteratorConcatArray.variants == 2 * .profiles.iteratorConcatArray.files
  and .profiles.iteratorConcatShape.files >= 5 and .profiles.iteratorConcatShape.variants == 2 * .profiles.iteratorConcatShape.files
  and .profiles.iteratorConcatMeta.files >= 3 and .profiles.iteratorConcatMeta.variants == 2 * .profiles.iteratorConcatMeta.files
  and .profiles.tryErrors.files >= 2 and .profiles.tryErrors.variants == 2 * .profiles.tryErrors.files
  and .profiles.regExpLiteral.files >= 21 and .profiles.regExpLiteral.variants == 2 * .profiles.regExpLiteral.files
  and .profiles.tryCompletion.files >= 1 and .profiles.tryCompletion.variants == 2 * .profiles.tryCompletion.files
  and ([.differences.proofs[] | select(.profile == "iteratorConcatSteps")] | length) == 1
  and .profiles.iteratorConcatSteps.files >= 2 and .profiles.iteratorConcatSteps.variants == 2 * .profiles.iteratorConcatSteps.files
  and .profiles.regExpContext.files >= 81 and .profiles.regExpContext.variants == 2 * .profiles.regExpContext.files
  and .profiles.trySwitch.files >= 2 and .profiles.trySwitch.variants == 2 * .profiles.trySwitch.files
  and .profiles.iteratorIndexed.files >= 18 and .profiles.iteratorIndexed.variants == 2 * .profiles.iteratorIndexed.files
  and .profiles.dateOrder.files >= 4 and .profiles.dateOrder.variants == 2 * .profiles.dateOrder.files
  and .profiles.dateOrderArray.files >= 8 and .profiles.dateOrderArray.variants == 2 * .profiles.dateOrderArray.files
  and .profiles.switchMatch.files >= 5 and .profiles.switchMatch.variants == 2 * .profiles.switchMatch.files
  and .profiles.iteratorReentry.files >= 1 and .profiles.iteratorReentry.variants == 2 * .profiles.iteratorReentry.files
  and .profiles.regExpInvalid.files >= 65 and .profiles.regExpInvalid.variants == 2 * .profiles.regExpInvalid.files
  and .profiles.tryInteger.files >= 1 and .profiles.tryInteger.variants == 2 * .profiles.tryInteger.files
  and .profiles.iteratorActuals.files >= 8 and .profiles.iteratorActuals.variants == .profiles.iteratorActuals.files;

def regularExpressionsAndScopes:
  .profiles.regExpModifier.files >= 52 and .profiles.regExpModifier.variants == 2 * .profiles.regExpModifier.files
  and .profiles.regExpModeError.files >= 77 and .profiles.regExpModeError.variants == 2 * .profiles.regExpModeError.files
  and .profiles.regExpCopy.files >= 5 and .profiles.regExpCopy.variants == 2 * .profiles.regExpCopy.files
  and .profiles.regExpSource.files >= 3 and .profiles.regExpSource.variants == 2 * .profiles.regExpSource.files
  and .profiles.regExpIdentity.files >= 10 and .profiles.regExpIdentity.variants == 2 * .profiles.regExpIdentity.files
  and .profiles.staticArrow.files >= 8 and .profiles.staticArrow.variants == 2 * .profiles.staticArrow.files
  and .profiles.staticArrowUsing.files >= 1 and .profiles.staticArrowUsing.variants == 2 * .profiles.staticArrowUsing.files
  and .profiles.switchScope.files >= 5 and .profiles.switchScope.variants == 2 * .profiles.switchScope.files
  and .profiles.switchScopeEval.files >= 2 and .profiles.switchScopeEval.variants == .profiles.switchScopeEval.files
  and .profiles.ifChoice.files >= 16 and .profiles.ifChoice.variants == 2 * .profiles.ifChoice.files
  and .profiles.ifChoiceEval.files >= 1 and .profiles.ifChoiceEval.variants == 2 * .profiles.ifChoiceEval.files
  and .profiles.iteratorBuffer.files >= 9 and .profiles.iteratorBuffer.variants == 2 * .profiles.iteratorBuffer.files
  and .profiles.regExpCoercion.files >= 10 and .profiles.regExpCoercion.variants == 2 * .profiles.regExpCoercion.files
  and .profiles.letLine.files >= 4 and .profiles.letLine.variants == .profiles.letLine.files
  and .profiles.iteratorArrayMeta.files >= 4 and .profiles.iteratorArrayMeta.variants == 2 * .profiles.iteratorArrayMeta.files
  and .profiles.iteratorArrayCtor.files >= 1 and .profiles.iteratorArrayCtor.variants == 2 * .profiles.iteratorArrayCtor.files
  and .profiles.regExpBuilt.files >= 16 and .profiles.regExpBuilt.variants == 2 * .profiles.regExpBuilt.files
  and .profiles.regExpKind.files >= 8 and .profiles.regExpKind.variants == 2 * .profiles.regExpKind.files
  and .profiles.labelAwait.files >= 2 and .profiles.labelAwait.variants == 2 * .profiles.labelAwait.files
  and .profiles.labelYield.files >= 2 and .profiles.labelYield.variants == .profiles.labelYield.files
  and .profiles.labelBreak.files >= 1 and .profiles.labelBreak.variants == 2 * .profiles.labelBreak.files
  and .profiles.iteratorDetach.files >= 1 and .profiles.iteratorDetach.variants == 2 * .profiles.iteratorDetach.files
  and .profiles.iteratorResize.files >= 6 and .profiles.iteratorResize.variants == 2 * .profiles.iteratorResize.files
  and .profiles.iteratorRegrow.files >= 3 and .profiles.iteratorRegrow.variants == 2 * .profiles.iteratorRegrow.files
  and .profiles.jumpCatch.files >= 4 and .profiles.jumpCatch.variants == 2 * .profiles.jumpCatch.files
  and .profiles.regExpModifierParts.files >= 1 and .profiles.regExpModifierParts.variants == 2 * .profiles.regExpModifierParts.files
  and .profiles.jumpLine.files >= 2 and .profiles.jumpLine.variants == 2 * .profiles.jumpLine.files
  and .profiles.regExpGuard.files >= 14 and .profiles.regExpGuard.variants == 2 * .profiles.regExpGuard.files
  and .profiles.jumpSum.files >= 2 and .profiles.jumpSum.variants == 2 * .profiles.jumpSum.files
  and .profiles.jumpEval.files >= 2 and .profiles.jumpEval.variants == 2 * .profiles.jumpEval.files
  and .profiles.iteratorCopy.files >= 12 and .profiles.iteratorCopy.variants == 2 * .profiles.iteratorCopy.files
  and .profiles.regExpEscape.files >= 8 and .profiles.regExpEscape.variants == 2 * .profiles.regExpEscape.files
  and .profiles.temporalYear.files >= 132 and .profiles.temporalYear.variants == 2 * .profiles.temporalYear.files
  and .profiles.temporalEra.files >= 22 and .profiles.temporalEra.variants == 2 * .profiles.temporalEra.files
  and .profiles.regExpEscapeParts.files >= 2 and .profiles.regExpEscapeParts.variants == 2 * .profiles.regExpEscapeParts.files
  and .profiles.iteratorMap.files >= 6 and .profiles.iteratorMap.variants == 2 * .profiles.iteratorMap.files
  and .profiles.iteratorMapSloppy.files >= 2 and .profiles.iteratorMapSloppy.variants == .profiles.iteratorMapSloppy.files
  and .profiles.iteratorMapStrict.files >= 2 and .profiles.iteratorMapStrict.variants == .profiles.iteratorMapStrict.files
  and .profiles.regExpEscapeType.files >= 1 and .profiles.regExpEscapeType.variants == 2 * .profiles.regExpEscapeType.files
  and .profiles.jumpLet.files >= 7 and .profiles.jumpLet.variants == 2 * .profiles.jumpLet.files
  and .profiles.iteratorBuild.files >= 4 and .profiles.iteratorBuild.variants == 2 * .profiles.iteratorBuild.files
  and .profiles.iteratorBuildProperties.files >= 2 and .profiles.iteratorBuildProperties.variants == 2 * .profiles.iteratorBuildProperties.files
  and .profiles.regExpEscapeLoop.files >= 3 and .profiles.regExpEscapeLoop.variants == 2 * .profiles.regExpEscapeLoop.files
  and .profiles.jumpGroup.files >= 2 and .profiles.jumpGroup.variants == 2 * .profiles.jumpGroup.files
  and .profiles.iteratorCells.files >= 7 and .profiles.iteratorCells.variants == 2 * .profiles.iteratorCells.files
  and .profiles.iteratorCellsArray.files >= 1 and .profiles.iteratorCellsArray.variants == 2 * .profiles.iteratorCellsArray.files
  and .profiles.regExpUnicodeError.files >= 8 and .profiles.regExpUnicodeError.variants == 2 * .profiles.regExpUnicodeError.files
  and .profiles.regExpUnicodeLoop.files >= 3 and .profiles.regExpUnicodeLoop.variants == 2 * .profiles.regExpUnicodeLoop.files
  and .profiles.jumpBlock.files >= 4 and .profiles.jumpBlock.variants == 2 * .profiles.jumpBlock.files
  and .profiles.iteratorMutate.files >= 6 and .profiles.iteratorMutate.variants == 2 * .profiles.iteratorMutate.files
  and .profiles.regExpFold.files >= 15 and .profiles.regExpFold.variants == 2 * .profiles.regExpFold.files
  and .profiles.regExpDelimiter.files >= 11 and .profiles.regExpDelimiter.variants == 2 * .profiles.regExpDelimiter.files
  and .profiles.lexicalInit.files >= 17 and .profiles.lexicalInit.variants == 2 * .profiles.lexicalInit.files
  and .profiles.iteratorFind.files >= 26 and .profiles.iteratorFind.variants == 2 * .profiles.iteratorFind.files
  and .profiles.iteratorFindStrict.files >= 4 and .profiles.iteratorFindStrict.variants == .profiles.iteratorFindStrict.files
  and .profiles.iteratorFindSloppy.files >= 4 and .profiles.iteratorFindSloppy.variants == .profiles.iteratorFindSloppy.files
  and .profiles.iteratorBoolean.files >= 9 and .profiles.iteratorBoolean.variants == 2 * .profiles.iteratorBoolean.files
  and .profiles.iteratorBooleanArray.files >= 6 and .profiles.iteratorBooleanArray.variants == 2 * .profiles.iteratorBooleanArray.files
  and .profiles.iteratorMembers.files >= 1 and .profiles.iteratorMembers.variants == 2 * .profiles.iteratorMembers.files
  and .profiles.iteratorMembersProperties.files >= 13 and .profiles.iteratorMembersProperties.variants == 2 * .profiles.iteratorMembersProperties.files
  and .profiles.lexicalFor.files >= 5 and .profiles.lexicalFor.variants == 2 * .profiles.lexicalFor.files
  and .profiles.iteratorAsyncMeta.files >= 3 and .profiles.iteratorAsyncMeta.variants == 2 * .profiles.iteratorAsyncMeta.files
  and .profiles.iteratorAsyncCtor.files >= 1 and .profiles.iteratorAsyncCtor.variants == 2 * .profiles.iteratorAsyncCtor.files
  and .profiles.lexicalSwitch.files >= 6 and .profiles.lexicalSwitch.variants == 2 * .profiles.lexicalSwitch.files
  and .profiles.iteratorScope.files >= 4 and .profiles.iteratorScope.variants == 2 * .profiles.iteratorScope.files
  and .profiles.regExpPoint.files >= 3 and .profiles.regExpPoint.variants == 2 * .profiles.regExpPoint.files
  and .profiles.lexicalUpdate.files >= 3 and .profiles.lexicalUpdate.variants == 2 * .profiles.lexicalUpdate.files
  and .profiles.lexicalShadow.files >= 4 and .profiles.lexicalShadow.variants == 2 * .profiles.lexicalShadow.files
  and .profiles.regExpDot.files >= 4 and .profiles.regExpDot.variants == 2 * .profiles.regExpDot.files
  and .profiles.lexicalCapture.files >= 3 and .profiles.lexicalCapture.variants == 2 * .profiles.lexicalCapture.files
  and .profiles.regExpControl.files >= 2 and .profiles.regExpControl.variants == 2 * .profiles.regExpControl.files
  and .profiles.iteratorResizeCallback.files >= 22 and .profiles.iteratorResizeCallback.variants == 2 * .profiles.iteratorResizeCallback.files
  and .profiles.blockAbrupt.files >= 2 and .profiles.blockAbrupt.variants == 2 * .profiles.blockAbrupt.files
  and .profiles.regExpColumns.files >= 3 and .profiles.regExpColumns.variants == 2 * .profiles.regExpColumns.files
  and .profiles.returnFlow.files >= 4 and .profiles.returnFlow.variants == 2 * .profiles.returnFlow.files
  and .profiles.regExpRelation.files >= 4 and .profiles.regExpRelation.variants == 2 * .profiles.regExpRelation.files
  and .profiles.iteratorAttempt.files >= 11 and .profiles.iteratorAttempt.variants == 2 * .profiles.iteratorAttempt.files
  and .profiles.regExpAccessor.files >= 3 and .profiles.regExpAccessor.variants == 2 * .profiles.regExpAccessor.files
  and .profiles.lexicalDynamic.files >= 7 and .profiles.lexicalDynamic.variants == 2 * .profiles.lexicalDynamic.files
  and .profiles.lexicalDynamicStrict.files >= 2 and .profiles.lexicalDynamicStrict.variants == .profiles.lexicalDynamicStrict.files
  and .profiles.lexicalDirectSloppy.files >= 1 and .profiles.lexicalDirectSloppy.variants == .profiles.lexicalDirectSloppy.files
  and .profiles.lexicalNamesSloppy.files >= 3 and .profiles.lexicalNamesSloppy.variants == .profiles.lexicalNamesSloppy.files
  and .profiles.regExpHierarchy.files >= 8 and .profiles.regExpHierarchy.variants == 2 * .profiles.regExpHierarchy.files
  and .profiles.variableHoist.files >= 5 and .profiles.variableHoist.variants == 2 * .profiles.variableHoist.files
  and .profiles.variableHoistEval.files >= 1 and .profiles.variableHoistEval.variants == .profiles.variableHoistEval.files
  and .profiles.regExpProperties.files >= 3 and .profiles.regExpProperties.variants == 2 * .profiles.regExpProperties.files
  and .profiles.variableGlobal.files >= 3 and .profiles.variableGlobal.variants == 2 * .profiles.variableGlobal.files
  and .profiles.variableGlobalSloppy.files >= 1 and .profiles.variableGlobalSloppy.variants == .profiles.variableGlobalSloppy.files
  and .profiles.iteratorStable.files >= 6 and .profiles.iteratorStable.variants == 2 * .profiles.iteratorStable.files
  and .profiles.iteratorStableArray.files >= 5 and .profiles.iteratorStableArray.variants == 2 * .profiles.iteratorStableArray.files
  and .profiles.regExpFlagRows.files >= 1 and .profiles.regExpFlagRows.variants == 2 * .profiles.regExpFlagRows.files
  and .profiles.regExpOverride.files >= 3 and .profiles.regExpOverride.variants == 2 * .profiles.regExpOverride.files
  and .profiles.withEval.files >= 12 and .profiles.withEval.variants == .profiles.withEval.files
  and .profiles.temporalFuture.files >= 22 and .profiles.temporalFuture.variants == 2 * .profiles.temporalFuture.files
  and .profiles.temporalRejectLoop.files >= 29 and .profiles.temporalRejectLoop.variants == 2 * .profiles.temporalRejectLoop.files
  and .profiles.temporalDurationReject.files >= 60 and .profiles.temporalDurationReject.variants == 2 * .profiles.temporalDurationReject.files
  and .profiles.temporalDurationInfinity.files >= 27 and .profiles.temporalDurationInfinity.variants == 2 * .profiles.temporalDurationInfinity.files
  and .profiles.temporalDurationLimit.files >= 15 and .profiles.temporalDurationLimit.variants == 2 * .profiles.temporalDurationLimit.files
  and .profiles.temporalDurationString.files >= 10 and .profiles.temporalDurationString.variants == 2 * .profiles.temporalDurationString.files
  and .profiles.temporalDurationStringHelper.files >= 16 and .profiles.temporalDurationStringHelper.variants == 2 * .profiles.temporalDurationStringHelper.files
  and .profiles.temporalDurationOperand.files >= 4 and .profiles.temporalDurationOperand.variants == 2 * .profiles.temporalDurationOperand.files
  and .profiles.temporalDurationOperandHelper.files >= 12 and .profiles.temporalDurationOperandHelper.variants == 2 * .profiles.temporalDurationOperandHelper.files
  and .profiles.temporalFraction.files >= 16 and .profiles.temporalFraction.variants == 2 * .profiles.temporalFraction.files
  and .profiles.annexDynamicComment.files >= 6 and .profiles.annexDynamicComment.variants == 2 * .profiles.annexDynamicComment.files
  and .profiles.annexCallTarget.files >= 7 and .profiles.annexCallTarget.variants == .profiles.annexCallTarget.files
  and .profiles.methodTraitProbe.files >= 2 and .profiles.methodTraitProbe.variants == 2 * .profiles.methodTraitProbe.files
  and .profiles.regExpLocked.files >= 3 and .profiles.regExpLocked.variants == 2 * .profiles.regExpLocked.files
  and .profiles.regExpForeignStatic.files >= 2 and .profiles.regExpForeignStatic.variants == 2 * .profiles.regExpForeignStatic.files
  and .profiles.stringRepeatLoop.files >= 1 and .profiles.stringRepeatLoop.variants == 2 * .profiles.stringRepeatLoop.files
  and .profiles.stringLocaleEquivalence.files >= 2 and .profiles.stringLocaleEquivalence.variants == 2 * .profiles.stringLocaleEquivalence.files
  and .profiles.regExpNameBehind.files >= 1 and .profiles.regExpNameBehind.variants == 2 * .profiles.regExpNameBehind.files
  and .profiles.regExpExecColumns.files >= 1 and .profiles.regExpExecColumns.variants == 2 * .profiles.regExpExecColumns.files
  and .profiles.regExpShadowDescriptor.files >= 1 and .profiles.regExpShadowDescriptor.variants == 2 * .profiles.regExpShadowDescriptor.files
  and .profiles.regExpBufferQuantifier.files >= 2 and .profiles.regExpBufferQuantifier.variants == 2 * .profiles.regExpBufferQuantifier.files
  and .profiles.stringCasePoint.files >= 1 and .profiles.stringCasePoint.variants == 2 * .profiles.stringCasePoint.files
  and .profiles.regExpEvalInvalid.files >= 1 and .profiles.regExpEvalInvalid.variants == 2 * .profiles.regExpEvalInvalid.files
  and .profiles.regExpEvalMath.files >= 1 and .profiles.regExpEvalMath.variants == 2 * .profiles.regExpEvalMath.files
  and .profiles.stringReplaceStatics.files >= 1 and .profiles.stringReplaceStatics.variants == 2 * .profiles.stringReplaceStatics.files
  and .profiles.regExpForcedIndex.files >= 1 and .profiles.regExpForcedIndex.variants == 2 * .profiles.regExpForcedIndex.files
  and .profiles.regExpPastEnd.files >= 1 and .profiles.regExpPastEnd.variants == 2 * .profiles.regExpPastEnd.files
  and .profiles.regExpGuarded.files >= 1 and .profiles.regExpGuarded.variants == 2 * .profiles.regExpGuarded.files
  and .profiles.annexDateObject.files >= 2 and .profiles.annexDateObject.variants == 2 * .profiles.annexDateObject.files
  and .profiles.stringLocaleUnits.files >= 2 and .profiles.stringLocaleUnits.variants == 2 * .profiles.stringLocaleUnits.files
  and .profiles.dateWrappedText.files >= 1 and .profiles.dateWrappedText.variants == 2 * .profiles.dateWrappedText.files
  and .profiles.datePrototypeRoot.files >= 1 and .profiles.datePrototypeRoot.variants == 2 * .profiles.datePrototypeRoot.files
  and .profiles.dateTextBrand.files >= 1 and .profiles.dateTextBrand.variants == 2 * .profiles.dateTextBrand.files
  and .profiles.dateInvalidISO.files >= 1 and .profiles.dateInvalidISO.variants == 2 * .profiles.dateInvalidISO.files
  and .profiles.dateInvalidLimit.files >= 1 and .profiles.dateInvalidLimit.variants == 2 * .profiles.dateInvalidLimit.files
  and .profiles.dateMidnight.files >= 1 and .profiles.dateMidnight.variants == 2 * .profiles.dateMidnight.files
  and .profiles.dateFractionWrite.files >= 1 and .profiles.dateFractionWrite.variants == 2 * .profiles.dateFractionWrite.files
  and .profiles.dateCarryOverflow.files >= 1 and .profiles.dateCarryOverflow.variants == 2 * .profiles.dateCarryOverflow.files
  and .profiles.dateBoolean.files >= 1 and .profiles.dateBoolean.variants == 2 * .profiles.dateBoolean.files
  and .profiles.dateISOEdge.files >= 1 and .profiles.dateISOEdge.variants == 2 * .profiles.dateISOEdge.files
  and .profiles.dateHintMutable.files >= 1 and .profiles.dateHintMutable.variants == 2 * .profiles.dateHintMutable.files
  and .profiles.dateSetterEffects.files >= 1 and .profiles.dateSetterEffects.variants == 2 * .profiles.dateSetterEffects.files
  and .profiles.dateJSONSequence.files >= 1 and .profiles.dateJSONSequence.variants == 2 * .profiles.dateJSONSequence.files
  and .profiles.functionProtoFields.files >= 1 and .profiles.functionProtoFields.variants == 2 * .profiles.functionProtoFields.files
  and .profiles.functionBuiltinLength.files >= 1 and .profiles.functionBuiltinLength.variants == .profiles.functionBuiltinLength.files
  and .profiles.functionScriptLength.files >= 1 and .profiles.functionScriptLength.variants == .profiles.functionScriptLength.files
  and .profiles.functionNameEdits.files >= 1 and .profiles.functionNameEdits.variants == .profiles.functionNameEdits.files
  and .profiles.functionStaticName.files >= 1 and .profiles.functionStaticName.variants == 2 * .profiles.functionStaticName.files
  and .profiles.functionComputedName.files >= 2 and .profiles.functionComputedName.variants == 2 * .profiles.functionComputedName.files
  and .profiles.argumentLoopEdit.files >= 1 and .profiles.argumentLoopEdit.variants == 2 * .profiles.argumentLoopEdit.files
  and .profiles.argumentParamShadow.files >= 1 and .profiles.argumentParamShadow.variants == .profiles.argumentParamShadow.files
  and .profiles.argumentOwnAttributes.files >= 1 and .profiles.argumentOwnAttributes.variants == .profiles.argumentOwnAttributes.files
  and .profiles.argumentIsolation.files >= 1 and .profiles.argumentIsolation.variants == .profiles.argumentIsolation.files
  and .profiles.argumentIteratorFrames.files >= 1 and .profiles.argumentIteratorFrames.variants == .profiles.argumentIteratorFrames.files
  and .profiles.argumentCallee.files >= 1 and .profiles.argumentCallee.variants == .profiles.argumentCallee.files
  and .profiles.argumentPoisonMetadata.files >= 1 and .profiles.argumentPoisonMetadata.variants == 2 * .profiles.argumentPoisonMetadata.files
  and .profiles.functionSpreadPrimitive.files >= 1 and .profiles.functionSpreadPrimitive.variants == 2 * .profiles.functionSpreadPrimitive.files
  and .profiles.functionFinallyReturn.files >= 1 and .profiles.functionFinallyReturn.variants == 2 * .profiles.functionFinallyReturn.files
  and .profiles.functionRestNames.files >= 1 and .profiles.functionRestNames.variants == .profiles.functionRestNames.files
  and .profiles.functionHeritage.files >= 1 and .profiles.functionHeritage.variants == 2 * .profiles.functionHeritage.files
  and .profiles.functionLiteralClosure.files >= 3 and .profiles.functionLiteralClosure.variants == 2 * .profiles.functionLiteralClosure.files
  and .profiles.functionQueuedSearch.files >= 1 and .profiles.functionQueuedSearch.variants == 2 * .profiles.functionQueuedSearch.files
  and .profiles.functionMembership.files >= 1 and .profiles.functionMembership.variants == 2 * .profiles.functionMembership.files
  and .profiles.functionMembershipLoops.files >= 1 and .profiles.functionMembershipLoops.variants == 2 * .profiles.functionMembershipLoops.files
  and .profiles.functionProxyMetadata.files >= 1 and .profiles.functionProxyMetadata.variants == 2 * .profiles.functionProxyMetadata.files
  and .profiles.functionBoundFactory.files >= 1 and .profiles.functionBoundFactory.variants == 2 * .profiles.functionBoundFactory.files
  and .profiles.functionBodyConversion.files >= 1 and .profiles.functionBodyConversion.variants == 2 * .profiles.functionBodyConversion.files
  and .profiles.functionAnonymousBinding.files >= 1 and .profiles.functionAnonymousBinding.variants == 2 * .profiles.functionAnonymousBinding.files
  and .profiles.functionEvalWithParam.files >= 1 and .profiles.functionEvalWithParam.variants == .profiles.functionEvalWithParam.files
  and .profiles.functionParameterCuts.files >= 1 and .profiles.functionParameterCuts.variants == 2 * .profiles.functionParameterCuts.files
  and .profiles.functionCapturedThis.files >= 1 and .profiles.functionCapturedThis.variants == .profiles.functionCapturedThis.files
  and .profiles.functionStrictCaller.files >= 1 and .profiles.functionStrictCaller.variants == 2 * .profiles.functionStrictCaller.files
  and .profiles.functionEvalDeclaration.files >= 1 and .profiles.functionEvalDeclaration.variants == 2 * .profiles.functionEvalDeclaration.files
  and .profiles.argumentLengthView.files >= 1 and .profiles.argumentLengthView.variants == 2 * .profiles.argumentLengthView.files
  and .profiles.functionCallVectors.files >= 1 and .profiles.functionCallVectors.variants == .profiles.functionCallVectors.files
  and .profiles.functionApplyVectors.files >= 1 and .profiles.functionApplyVectors.variants == .profiles.functionApplyVectors.files
  and .profiles.functionNameFor.files >= 1 and .profiles.functionNameFor.variants == .profiles.functionNameFor.files
  and .profiles.functionNameBinding.files >= 1 and .profiles.functionNameBinding.variants == 2 * .profiles.functionNameBinding.files
  and .profiles.functionNameAssignment.files >= 1 and .profiles.functionNameAssignment.variants == .profiles.functionNameAssignment.files
  and .profiles.functionNameProperty.files >= 1 and .profiles.functionNameProperty.variants == 2 * .profiles.functionNameProperty.files
  and .profiles.functionNameMethod.files >= 1 and .profiles.functionNameMethod.variants == 2 * .profiles.functionNameMethod.files
  and .profiles.functionBuiltinPrototype.files >= 1 and .profiles.functionBuiltinPrototype.variants == 2 * .profiles.functionBuiltinPrototype.files
  and .profiles.functionBuiltinConstruct.files >= 1 and .profiles.functionBuiltinConstruct.variants == 2 * .profiles.functionBuiltinConstruct.files
  and .profiles.annexHtml.files >= 30 and .profiles.annexHtml.variants == 2 * .profiles.annexHtml.files
  and .profiles.yieldRelation.files >= 2 and .profiles.yieldRelation.variants == 2 * .profiles.yieldRelation.files
  and .profiles.yieldWith.files >= 1 and .profiles.yieldWith.variants == .profiles.yieldWith.files
  and .profiles.yieldOperand.files >= 2 and .profiles.yieldOperand.variants == 2 * .profiles.yieldOperand.files
  and .profiles.yieldLiteral.files >= 2 and .profiles.yieldLiteral.variants == 2 * .profiles.yieldLiteral.files
  and .profiles.generatorArityNames.files >= 3 and .profiles.generatorArityNames.variants == 2 * .profiles.generatorArityNames.files
  and .profiles.generatorArity.files >= 11 and .profiles.generatorArity.variants == 2 * .profiles.generatorArity.files
  and .profiles.generatorCaptured.files >= 6 and .profiles.generatorCaptured.variants == .profiles.generatorCaptured.files
  and .profiles.generatorClosed.files >= 2 and .profiles.generatorClosed.variants == 2 * .profiles.generatorClosed.files
  and .profiles.generatorFrozen.files >= 2 and .profiles.generatorFrozen.variants == .profiles.generatorFrozen.files
  and .profiles.generatorFrozenStrict.files >= 2 and .profiles.generatorFrozenStrict.variants == .profiles.generatorFrozenStrict.files
  and .profiles.generatorFormal.files >= 3 and .profiles.generatorFormal.variants == 2 * .profiles.generatorFormal.files
  and .profiles.generatorAwait.files >= 8 and .profiles.generatorAwait.variants == 2 * .profiles.generatorAwait.files
  and .profiles.generatorYieldGlobal.files >= 1 and .profiles.generatorYieldGlobal.variants == .profiles.generatorYieldGlobal.files
  and .profiles.generatorGoal.files >= 5 and .profiles.generatorGoal.variants == 2 * .profiles.generatorGoal.files
  and .profiles.generatorGoalIntrinsic.files >= 1 and .profiles.generatorGoalIntrinsic.variants == 2 * .profiles.generatorGoalIntrinsic.files
  and .profiles.asiCall.files >= 11 and .profiles.asiCall.variants == 2 * .profiles.asiCall.files
  and .profiles.asiFlow.files >= 56 and .profiles.asiFlow.variants == 2 * .profiles.asiFlow.files
  and .profiles.usingScope.files >= 9 and .profiles.usingScope.variants == 2 * .profiles.usingScope.files
  and .profiles.usingScopeAsync.files >= 12 and .profiles.usingScopeAsync.variants == 2 * .profiles.usingScopeAsync.files
  and .profiles.usingCheckpoint.files >= 2 and .profiles.usingCheckpoint.variants == 2 * .profiles.usingCheckpoint.files
  and .profiles.usingInvalid.files >= 5 and .profiles.usingInvalid.variants == 2 * .profiles.usingInvalid.files
  and .profiles.usingInvalidAsync.files >= 8 and .profiles.usingInvalidAsync.variants == 2 * .profiles.usingInvalidAsync.files
  and .profiles.usingOrder.files >= 3 and .profiles.usingOrder.variants == 2 * .profiles.usingOrder.files
  and .profiles.usingOrderAsync.files >= 3 and .profiles.usingOrderAsync.variants == 2 * .profiles.usingOrderAsync.files
  and .profiles.usingAccess.files >= 5 and .profiles.usingAccess.variants == 2 * .profiles.usingAccess.files
  and .profiles.usingAccessAsync.files >= 10 and .profiles.usingAccessAsync.variants == 2 * .profiles.usingAccessAsync.files
  and .profiles.usingAccessOrder.files >= 3 and .profiles.usingAccessOrder.variants == 2 * .profiles.usingAccessOrder.files
  and .profiles.usingThrow.files >= 2 and .profiles.usingThrow.variants == 2 * .profiles.usingThrow.files
  and .profiles.usingThrowAsync.files >= 2 and .profiles.usingThrowAsync.variants == 2 * .profiles.usingThrowAsync.files
  and .profiles.usingAborted.files >= 2 and .profiles.usingAborted.variants == 2 * .profiles.usingAborted.files
  and .profiles.usingAbortedAsync.files >= 4 and .profiles.usingAbortedAsync.variants == 2 * .profiles.usingAbortedAsync.files
  and .profiles.usingLoop.files >= 2 and .profiles.usingLoop.variants == 2 * .profiles.usingLoop.files
  and .profiles.usingLoopAsync.files >= 4 and .profiles.usingLoopAsync.variants == 2 * .profiles.usingLoopAsync.files
  and .profiles.usingSuspend.files >= 3 and .profiles.usingSuspend.variants == 2 * .profiles.usingSuspend.files
  and .profiles.usingName.files >= 5 and .profiles.usingName.variants == 2 * .profiles.usingName.files
  and .profiles.usingNameAsync.files >= 5 and .profiles.usingNameAsync.variants == 2 * .profiles.usingNameAsync.files
  and .profiles.usingSyntax.files >= 1 and .profiles.usingSyntax.variants == 2 * .profiles.usingSyntax.files
  and .profiles.usingSyntaxAsync.files >= 1 and .profiles.usingSyntaxAsync.variants == 2 * .profiles.usingSyntaxAsync.files
  and .profiles.usingSyntaxSloppy.files >= 1 and .profiles.usingSyntaxSloppy.variants == .profiles.usingSyntaxSloppy.files
  and .profiles.usingSyntaxSloppyAsync.files >= 1 and .profiles.usingSyntaxSloppyAsync.variants == .profiles.usingSyntaxSloppyAsync.files
  and .profiles.usingConstant.files >= 2 and .profiles.usingConstant.variants == 2 * .profiles.usingConstant.files
  and .profiles.usingConstantAsync.files >= 1 and .profiles.usingConstantAsync.variants == 2 * .profiles.usingConstantAsync.files
  and .profiles.usingEval.files >= 1 and .profiles.usingEval.variants == 2 * .profiles.usingEval.files
  and .profiles.usingEvalAsync.files >= 1 and .profiles.usingEvalAsync.variants == 2 * .profiles.usingEvalAsync.files
  and .profiles.usingShadow.files >= 1 and .profiles.usingShadow.variants == 2 * .profiles.usingShadow.files
  and .profiles.usingShadowAsync.files >= 1 and .profiles.usingShadowAsync.variants == 2 * .profiles.usingShadowAsync.files
  and .profiles.usingThen.files >= 1 and .profiles.usingThen.variants == 2 * .profiles.usingThen.files
  and .profiles.shadowBase.files >= 6 and .profiles.shadowBase.variants == 2 * .profiles.shadowBase.files
  and .profiles.shadowBaseProperty.files >= 11 and .profiles.shadowBaseProperty.variants == 2 * .profiles.shadowBaseProperty.files
  and .profiles.shadowBaseCtor.files >= 1 and .profiles.shadowBaseCtor.variants == 2 * .profiles.shadowBaseCtor.files
  and .profiles.shadowGate.files >= 4 and .profiles.shadowGate.variants == 2 * .profiles.shadowGate.files
  and .profiles.shadowGateCtor.files >= 2 and .profiles.shadowGateCtor.variants == 2 * .profiles.shadowGateCtor.files
  and .profiles.shadowEval.files >= 4 and .profiles.shadowEval.variants == 2 * .profiles.shadowEval.files
  and .profiles.shadowEvalOther.files >= 1 and .profiles.shadowEvalOther.variants == 2 * .profiles.shadowEvalOther.files
  and .profiles.shadowWrap.files >= 4 and .profiles.shadowWrap.variants == 2 * .profiles.shadowWrap.files
  and .profiles.shadowWrapProperty.files >= 2 and .profiles.shadowWrapProperty.variants == 2 * .profiles.shadowWrapProperty.files
  and .profiles.shadowCall.files >= 8 and .profiles.shadowCall.variants == 2 * .profiles.shadowCall.files
  and .profiles.shadowEffects.files >= 5 and .profiles.shadowEffects.variants == 2 * .profiles.shadowEffects.files
  and .profiles.shadowRoute.files >= 3 and .profiles.shadowRoute.variants == 2 * .profiles.shadowRoute.files
  and .profiles.shadowOrigin.files >= 2 and .profiles.shadowOrigin.variants == 2 * .profiles.shadowOrigin.files
  and .profiles.shadowCatalogue.files >= 2 and .profiles.shadowCatalogue.variants == 2 * .profiles.shadowCatalogue.files
  and .profiles.shadowSymbol.files >= 1 and .profiles.shadowSymbol.variants == 2 * .profiles.shadowSymbol.files
  and .profiles.shadowGlobalsAvailable.files >= 1 and .profiles.shadowGlobalsAvailable.variants == 2 * .profiles.shadowGlobalsAvailable.files
  and .profiles.whiteScript.files >= 25 and .profiles.whiteScript.variants == 2 * .profiles.whiteScript.files
  and .profiles.whiteScriptEval.files >= 17 and .profiles.whiteScriptEval.variants == 2 * .profiles.whiteScriptEval.files
  and .profiles.directive.files >= 24 and .profiles.directive.variants == .profiles.directive.files
  and .profiles.directiveWrite.files >= 17 and .profiles.directiveWrite.variants == .profiles.directiveWrite.files
  and .profiles.directiveEval.files >= 8 and .profiles.directiveEval.variants == .profiles.directiveEval.files
  and .profiles.languageWords.files >= 23 and .profiles.languageWords.variants == 2 * .profiles.languageWords.files
  and .profiles.languageWordsSloppy.files >= 7 and .profiles.languageWordsSloppy.variants == .profiles.languageWordsSloppy.files
  and .profiles.wordTable.files >= 1 and .profiles.wordTable.variants == 2 * .profiles.wordTable.files
  and .profiles.identifierProps.files >= 12 and .profiles.identifierProps.variants == 2 * .profiles.identifierProps.files
  and .profiles.lineBreaks.files >= 15 and .profiles.lineBreaks.variants == 2 * .profiles.lineBreaks.files
  and .profiles.commentBinding.files >= 2 and .profiles.commentBinding.variants == 2 * .profiles.commentBinding.files
  and .profiles.lineEval.files >= 9 and .profiles.lineEval.variants == 2 * .profiles.lineEval.files
  and .profiles.hashbangScript.files >= 5 and .profiles.hashbangScript.variants == .profiles.hashbangScript.files
  and .profiles.hashbangEval.files >= 3 and .profiles.hashbangEval.variants == 2 * .profiles.hashbangEval.files
  and .profiles.hashbangFunction.files >= 1 and .profiles.hashbangFunction.variants == 2 * .profiles.hashbangFunction.files
  and .profiles.commentUnits.files >= 1 and .profiles.commentUnits.variants == 2 * .profiles.commentUnits.files
  and .profiles.commentUnitsHex.files >= 1 and .profiles.commentUnitsHex.variants == 2 * .profiles.commentUnitsHex.files
  and .profiles.globalTop.files >= 2 and .profiles.globalTop.variants == 2 * .profiles.globalTop.files
  and .profiles.globalTopSloppy.files >= 2 and .profiles.globalTopSloppy.variants == .profiles.globalTopSloppy.files
  and .profiles.globalTopStrict.files >= 3 and .profiles.globalTopStrict.variants == .profiles.globalTopStrict.files
  and .profiles.globalLayer.files >= 3 and .profiles.globalLayer.variants == 2 * .profiles.globalLayer.files
  and .profiles.globalLayerSloppy.files >= 2 and .profiles.globalLayerSloppy.variants == .profiles.globalLayerSloppy.files
  and .profiles.globalBridge.files >= 5 and .profiles.globalBridge.variants == 2 * .profiles.globalBridge.files
  and .profiles.globalSelected.files >= 2 and .profiles.globalSelected.variants == 2 * .profiles.globalSelected.files
  and .profiles.globalSelectedEval.files >= 1 and .profiles.globalSelectedEval.variants == 2 * .profiles.globalSelectedEval.files
  and .profiles.globalHelper.files >= 4 and .profiles.globalHelper.variants == 2 * .profiles.globalHelper.files
  and .profiles.identifierWalk.files >= 5 and .profiles.identifierWalk.variants == 2 * .profiles.identifierWalk.files
  and .profiles.identifierWalkSloppy.files >= 5 and .profiles.identifierWalkSloppy.variants == .profiles.identifierWalkSloppy.files
  and .profiles.identifierRead.files >= 2 and .profiles.identifierRead.variants == 2 * .profiles.identifierRead.files
  and .profiles.callTarget.files >= 8 and .profiles.callTarget.variants == 2 * .profiles.callTarget.files
  and .profiles.targetLines.files >= 1 and .profiles.targetLines.variants == 2 * .profiles.targetLines.files
  and .profiles.targetSuper.files >= 2 and .profiles.targetSuper.variants == 2 * .profiles.targetSuper.files
  and .profiles.asyncTargetUnary.files >= 1 and .profiles.asyncTargetUnary.variants == 2 * .profiles.asyncTargetUnary.files
  and .profiles.restArguments.files >= 4 and .profiles.restArguments.variants == 2 * .profiles.restArguments.files
  and .profiles.restCapture.files >= 2 and .profiles.restCapture.variants == 2 * .profiles.restCapture.files
  and .profiles.restSubclass.files >= 1 and .profiles.restSubclass.variants == 2 * .profiles.restSubclass.files
  and .profiles.formalPatterns.files >= 17 and .profiles.formalPatterns.variants == 2 * .profiles.formalPatterns.files
  and .profiles.awaitName.files >= 6 and .profiles.awaitName.variants == 2 * .profiles.awaitName.files
  and .profiles.asyncAwaitReaction.files >= 7 and .profiles.asyncAwaitReaction.variants == 2 * .profiles.asyncAwaitReaction.files
  and .profiles.asyncAwaitOrder.files >= 3 and .profiles.asyncAwaitOrder.variants == 2 * .profiles.asyncAwaitOrder.files
  and .profiles.derivedThis.files >= 3 and .profiles.derivedThis.variants == 2 * .profiles.derivedThis.files
  and .profiles.derivedReturn.files >= 1 and .profiles.derivedReturn.variants == 2 * .profiles.derivedReturn.files
  and .profiles.asyncClassSuper.files >= 2 and .profiles.asyncClassSuper.variants == 2 * .profiles.asyncClassSuper.files
  and .profiles.classPromise.files >= 1 and .profiles.classPromise.variants == 2 * .profiles.classPromise.files
  and .profiles.classInnerName.files >= 3 and .profiles.classInnerName.variants == 2 * .profiles.classInnerName.files
  and .profiles.classEntry.files >= 3 and .profiles.classEntry.variants == 2 * .profiles.classEntry.files
  and .profiles.callerPolicyStrict.files >= 2 and .profiles.callerPolicyStrict.variants == .profiles.callerPolicyStrict.files
  and .profiles.callerPolicy.files >= 47 and .profiles.callerPolicy.variants == .profiles.callerPolicy.files
  and .profiles.callerPolicyDynamic.files >= 6 and .profiles.callerPolicyDynamic.variants == .profiles.callerPolicyDynamic.files
  and .profiles.callerLegacy.files >= 16 and .profiles.callerLegacy.variants == .profiles.callerLegacy.files
  and .profiles.callerLegacyDynamic.files >= 5 and .profiles.callerLegacyDynamic.variants == .profiles.callerLegacyDynamic.files
  and .profiles.classPoison.files >= 3 and .profiles.classPoison.variants == 2 * .profiles.classPoison.files
  and .profiles.classLabels.files >= 1 and .profiles.classLabels.variants == 2 * .profiles.classLabels.files
  and .profiles.classCaptureArgs.files >= 2 and .profiles.classCaptureArgs.variants == 2 * .profiles.classCaptureArgs.files
  and .profiles.classForwardArgs.files >= 1 and .profiles.classForwardArgs.variants == 2 * .profiles.classForwardArgs.files
  and .profiles.simpleFormal.files >= 7 and .profiles.simpleFormal.variants == .profiles.simpleFormal.files
  and .profiles.simpleFormalEval.files >= 1 and .profiles.simpleFormalEval.variants == .profiles.simpleFormalEval.files
  and .profiles.immediateCalls.files >= 1 and .profiles.immediateCalls.variants == 2 * .profiles.immediateCalls.files
  and .profiles.scriptReceiver.files >= 1 and .profiles.scriptReceiver.variants == 2 * .profiles.scriptReceiver.files
  and .profiles.scriptReceiverSloppy.files >= 1 and .profiles.scriptReceiverSloppy.variants == .profiles.scriptReceiverSloppy.files
  and .profiles.scriptReceiverDynamic.files >= 3 and .profiles.scriptReceiverDynamic.variants == 2 * .profiles.scriptReceiverDynamic.files
  and .profiles.annexEscape.files >= 13 and .profiles.annexEscape.variants == 2 * .profiles.annexEscape.files
  and .profiles.annexEscapeScalar.files >= 4 and .profiles.annexEscapeScalar.variants == 2 * .profiles.annexEscapeScalar.files
  and .profiles.annexEscapeSurface.files >= 2 and .profiles.annexEscapeSurface.variants == 2 * .profiles.annexEscapeSurface.files
  and .profiles.annexEscapeSurfaceProperty.files >= 2 and .profiles.annexEscapeSurfaceProperty.variants == 2 * .profiles.annexEscapeSurfaceProperty.files
  and .profiles.annexEscapeHooks.files >= 10 and .profiles.annexEscapeHooks.variants == 2 * .profiles.annexEscapeHooks.files
  and .profiles.relationalEffects.files >= 9 and .profiles.relationalEffects.variants == 2 * .profiles.relationalEffects.files
  and .profiles.additionPrimitive.files >= 5 and .profiles.additionPrimitive.variants == 2 * .profiles.additionPrimitive.files
  and .profiles.operatorHooks.files >= 8 and .profiles.operatorHooks.variants == 2 * .profiles.operatorHooks.files
  and .profiles.operatorEval.files >= 3 and .profiles.operatorEval.variants == 2 * .profiles.operatorEval.files
  and .profiles.operatorBoxes.files >= 2 and .profiles.operatorBoxes.variants == 2 * .profiles.operatorBoxes.files
  and .profiles.operatorBoxesDynamic.files >= 1 and .profiles.operatorBoxesDynamic.variants == 2 * .profiles.operatorBoxesDynamic.files
  and .profiles.operatorClock.files >= 1 and .profiles.operatorClock.variants == 2 * .profiles.operatorClock.files
  and .profiles.groupedRef.files >= 1 and .profiles.groupedRef.variants == 2 * .profiles.groupedRef.files
  and .profiles.groupedRefSloppy.files >= 2 and .profiles.groupedRefSloppy.variants == .profiles.groupedRefSloppy.files
  and .profiles.lineKeyword.files >= 5 and .profiles.lineKeyword.variants == 2 * .profiles.lineKeyword.files
  and .profiles.lineKeywordIntrinsic.files >= 1 and .profiles.lineKeywordIntrinsic.variants == 2 * .profiles.lineKeywordIntrinsic.files
  and .profiles.asyncSum.files >= 1 and .profiles.asyncSum.variants == 2 * .profiles.asyncSum.files
  and .profiles.operatorReference.files >= 2 and .profiles.operatorReference.variants == 2 * .profiles.operatorReference.files
  and .profiles.ermStack.files >= 2 and .profiles.ermStack.variants == 2 * .profiles.ermStack.files
  and .profiles.ermLocal.files >= 5 and .profiles.ermLocal.variants == 2 * .profiles.ermLocal.files
  and .profiles.ermLocalCompare.files >= 1 and .profiles.ermLocalCompare.variants == 2 * .profiles.ermLocalCompare.files
  and .profiles.asyncErmClosed.files >= 4 and .profiles.asyncErmClosed.variants == 2 * .profiles.asyncErmClosed.files
  and .profiles.asyncErmOrder.files >= 5 and .profiles.asyncErmOrder.variants == 2 * .profiles.asyncErmOrder.files
  and .profiles.asyncErmState.files >= 2 and .profiles.asyncErmState.variants == 2 * .profiles.asyncErmState.files
  and .profiles.asyncErmFailure.files >= 2 and .profiles.asyncErmFailure.variants == 2 * .profiles.asyncErmFailure.files
  and .profiles.asyncErmAbrupt.files >= 8 and .profiles.asyncErmAbrupt.variants == 2 * .profiles.asyncErmAbrupt.files
  and .profiles.asyncErmSuppressed.files >= 5 and .profiles.asyncErmSuppressed.variants == 2 * .profiles.asyncErmSuppressed.files
  and .profiles.harnessSelf.files >= 22 and .profiles.harnessSelf.variants == 2 * .profiles.harnessSelf.files
  and .profiles.asyncErmFlow.files >= 5 and .profiles.asyncErmFlow.variants == 2 * .profiles.asyncErmFlow.files
  and .profiles.asyncErmLoop.files >= 3 and .profiles.asyncErmLoop.variants == 2 * .profiles.asyncErmLoop.files
  and .profiles.asyncErmYield.files >= 1 and .profiles.asyncErmYield.variants == 2 * .profiles.asyncErmYield.files
  and .profiles.harnessArray.files >= 12 and .profiles.harnessArray.variants == 2 * .profiles.harnessArray.files
  and .profiles.harnessProbe.files >= 12 and .profiles.harnessProbe.variants == 2 * .profiles.harnessProbe.files
  and .profiles.asyncErmDiscard.files >= 1 and .profiles.asyncErmDiscard.variants == 2 * .profiles.asyncErmDiscard.files
  and .profiles.ermSync.files >= 2 and .profiles.ermSync.variants == 2 * .profiles.ermSync.files
  and .profiles.ermAdopt.files >= 1 and .profiles.ermAdopt.variants == 2 * .profiles.ermAdopt.files
  and .profiles.harnessRestore.files >= 5 and .profiles.harnessRestore.variants == 2 * .profiles.harnessRestore.files
  and .profiles.ermExceptions.files >= 1 and .profiles.ermExceptions.variants == 2 * .profiles.ermExceptions.files
  and .profiles.harnessVerify.files >= 6 and .profiles.harnessVerify.variants == 2 * .profiles.harnessVerify.files
  and .profiles.ermUse.files >= 1 and .profiles.ermUse.variants == 2 * .profiles.ermUse.files
  and .profiles.harnessMatrix.files >= 3 and .profiles.harnessMatrix.variants == 2 * .profiles.harnessMatrix.files
  and .profiles.ermCombined.files >= 1 and .profiles.ermCombined.variants == 2 * .profiles.ermCombined.files
  and .profiles.harnessAsyncSelf.files >= 2 and .profiles.harnessAsyncSelf.variants == 2 * .profiles.harnessAsyncSelf.files
  and .profiles.harnessAsyncSelfArray.files >= 2 and .profiles.harnessAsyncSelfArray.variants == 2 * .profiles.harnessAsyncSelfArray.files
  and .profiles.asyncHarnessDone.files >= 2 and .profiles.asyncHarnessDone.variants == 2 * .profiles.asyncHarnessDone.files
  and .profiles.asyncHarnessDoneArray.files >= 1 and .profiles.asyncHarnessDoneArray.variants == 2 * .profiles.asyncHarnessDoneArray.files
  and .profiles.asyncHarnessThrow.files >= 12 and .profiles.asyncHarnessThrow.variants == 2 * .profiles.asyncHarnessThrow.files
  and .profiles.asyncHarnessThrowRealm.files >= 1 and .profiles.asyncHarnessThrowRealm.variants == 2 * .profiles.asyncHarnessThrowRealm.files
  and .profiles.asyncHarnessThrowWait.files >= 1 and .profiles.asyncHarnessThrowWait.variants == 2 * .profiles.asyncHarnessThrowWait.files
  and .profiles.harnessDeep.files >= 7 and .profiles.harnessDeep.variants == 2 * .profiles.harnessDeep.files
  and .profiles.harnessCatchDetach.files >= 1 and .profiles.harnessCatchDetach.variants == 2 * .profiles.harnessCatchDetach.files
  and .profiles.harnessCatchMissing.files >= 1 and .profiles.harnessCatchMissing.variants == 2 * .profiles.harnessCatchMissing.files
  and .profiles.harnessCatchOrder.files >= 1 and .profiles.harnessCatchOrder.variants == 2 * .profiles.harnessCatchOrder.files
  and .profiles.harnessCatchTyped.files >= 1 and .profiles.harnessCatchTyped.variants == 2 * .profiles.harnessCatchTyped.files
  and .profiles.harnessProxy.files >= 2 and .profiles.harnessProxy.variants == 2 * .profiles.harnessProxy.files
  and .profiles.harnessTyped.files >= 1 and .profiles.harnessTyped.variants == 2 * .profiles.harnessTyped.files
  and .profiles.harnessRoster.files >= 1 and .profiles.harnessRoster.variants == 2 * .profiles.harnessRoster.files
  and .profiles.harnessColumns.files >= 1 and .profiles.harnessColumns.variants == 2 * .profiles.harnessColumns.files
  and .profiles.harnessFactsHex.files >= 1 and .profiles.harnessFactsHex.variants == 2 * .profiles.harnessFactsHex.files
  and .profiles.harnessFactsNaN.files >= 1 and .profiles.harnessFactsNaN.variants == 2 * .profiles.harnessFactsNaN.files
  and .profiles.harnessFactsLimit.files >= 1 and .profiles.harnessFactsLimit.variants == 2 * .profiles.harnessFactsLimit.files
  and .profiles.harnessFactsLocale.files >= 1 and .profiles.harnessFactsLocale.variants == 2 * .profiles.harnessFactsLocale.files
  and .profiles.harnessDates.files >= 1 and .profiles.harnessDates.variants == 2 * .profiles.harnessDates.files
  and .profiles.harnessRelative.files >= 1 and .profiles.harnessRelative.variants == 2 * .profiles.harnessRelative.files
  and .profiles.harnessConstruct.files >= 1 and .profiles.harnessConstruct.variants == 2 * .profiles.harnessConstruct.files
  and .profiles.harnessGlobalThis.files >= 1 and .profiles.harnessGlobalThis.variants == 2 * .profiles.harnessGlobalThis.files
  and .profiles.harnessGlobalIntrinsic.files >= 1 and .profiles.harnessGlobalIntrinsic.variants == 2 * .profiles.harnessGlobalIntrinsic.files
  and .profiles.harnessNative.files >= 1 and .profiles.harnessNative.variants == 2 * .profiles.harnessNative.files
  and .profiles.smCompile.files >= 4 and .profiles.smCompile.variants == 2 * .profiles.smCompile.files
  and .profiles.smEvalSyntax.files >= 3 and .profiles.smEvalSyntax.variants == 2 * .profiles.smEvalSyntax.files
  and .profiles.smGenerated.files >= 2 and .profiles.smGenerated.variants == 2 * .profiles.smGenerated.files
  and .profiles.smGeneratedSloppy.files >= 1 and .profiles.smGeneratedSloppy.variants == .profiles.smGeneratedSloppy.files
  and .profiles.smAwaitParams.files >= 1 and .profiles.smAwaitParams.variants == 2 * .profiles.smAwaitParams.files
  and .profiles.smAwaitArrow.files >= 1 and .profiles.smAwaitArrow.variants == 2 * .profiles.smAwaitArrow.files
  and .profiles.smAsyncConstruct.files >= 1 and .profiles.smAsyncConstruct.variants == 2 * .profiles.smAsyncConstruct.files
  and .profiles.smAsyncProperty.files >= 1 and .profiles.smAsyncProperty.variants == 2 * .profiles.smAsyncProperty.files
  and .profiles.smAsyncEscape.files >= 1 and .profiles.smAsyncEscape.variants == 2 * .profiles.smAsyncEscape.files
  and .profiles.smAsyncString.files >= 1 and .profiles.smAsyncString.variants == 2 * .profiles.smAsyncString.files
  and .profiles.smDelegate.files >= 7 and .profiles.smDelegate.variants == 2 * .profiles.smDelegate.files
  and .profiles.smShell.files >= 3 and .profiles.smShell.variants == 2 * .profiles.smShell.files
  and .profiles.smPoison.files >= 1 and .profiles.smPoison.variants == 2 * .profiles.smPoison.files
  and .profiles.smDispatch.files >= 1 and .profiles.smDispatch.variants == 2 * .profiles.smDispatch.files
  and .profiles.smNonObject.files >= 2 and .profiles.smNonObject.variants == 2 * .profiles.smNonObject.files
  and .profiles.smBreak.files >= 1 and .profiles.smBreak.variants == 2 * .profiles.smBreak.files
  and .profiles.smClose.files >= 1 and .profiles.smClose.variants == 2 * .profiles.smClose.files
  and .profiles.smPromiseMeta.files >= 2 and .profiles.smPromiseMeta.variants == 2 * .profiles.smPromiseMeta.files
  and .profiles.smPromiseReaction.files >= 3 and .profiles.smPromiseReaction.variants == 2 * .profiles.smPromiseReaction.files
  and .profiles.smPromiseGetV.files >= 1 and .profiles.smPromiseGetV.variants == .profiles.smPromiseGetV.files
  and .profiles.smGeneratorJob.files >= 1 and .profiles.smGeneratorJob.variants == 2 * .profiles.smGeneratorJob.files
  and .profiles.smFinally.files >= 1 and .profiles.smFinally.variants == 2 * .profiles.smFinally.files
  and .profiles.smGeneratorObjects.files >= 1 and .profiles.smGeneratorObjects.variants == 2 * .profiles.smGeneratorObjects.files
  and .profiles.smYieldIdentifier.files >= 1 and .profiles.smYieldIdentifier.variants == .profiles.smYieldIdentifier.files
  and .profiles.smCapturedGc.files >= 1 and .profiles.smCapturedGc.variants == 2 * .profiles.smCapturedGc.files
  and .profiles.smGeneratorRows.files >= 1 and .profiles.smGeneratorRows.variants == 2 * .profiles.smGeneratorRows.files
  and .profiles.smGeneratorSyntax.files >= 1 and .profiles.smGeneratorSyntax.variants == .profiles.smGeneratorSyntax.files
  and .profiles.smGeneratorRuntime.files >= 1 and .profiles.smGeneratorRuntime.variants == 2 * .profiles.smGeneratorRuntime.files
  and .profiles.smIterationGc.files >= 1 and .profiles.smIterationGc.variants == .profiles.smIterationGc.files
  and .profiles.smStrictSyntax.files >= 9 and .profiles.smStrictSyntax.variants == 2 * .profiles.smStrictSyntax.files
  and .profiles.smStrictControl.files >= 2 and .profiles.smStrictControl.variants == 2 * .profiles.smStrictControl.files
  and .profiles.smStrictFormals.files >= 2 and .profiles.smStrictFormals.variants == 2 * .profiles.smStrictFormals.files
  and .profiles.smStrictLegacy.files >= 2 and .profiles.smStrictLegacy.variants == 2 * .profiles.smStrictLegacy.files
  and .profiles.smStrictPrologue.files >= 1 and .profiles.smStrictPrologue.variants == 2 * .profiles.smStrictPrologue.files
  and .profiles.smStrictPrologueSloppy.files >= 1 and .profiles.smStrictPrologueSloppy.variants == .profiles.smStrictPrologueSloppy.files
  and .profiles.smStrictStatement.files >= 1 and .profiles.smStrictStatement.variants == 2 * .profiles.smStrictStatement.files
  and .profiles.smStrictProperties.files >= 1 and .profiles.smStrictProperties.variants == 2 * .profiles.smStrictProperties.files
  and .profiles.smStrictArray.files >= 6 and .profiles.smStrictArray.variants == 2 * .profiles.smStrictArray.files
  and .profiles.smStrictShrink.files >= 1 and .profiles.smStrictShrink.variants == .profiles.smStrictShrink.files
  and .profiles.smStrictWrites.files >= 4 and .profiles.smStrictWrites.variants == 2 * .profiles.smStrictWrites.files
  and .profiles.smStrictLast.files >= 1 and .profiles.smStrictLast.variants == 2 * .profiles.smStrictLast.files
  and .profiles.smStrictFrozen.files >= 1 and .profiles.smStrictFrozen.variants == 2 * .profiles.smStrictFrozen.files
  and .profiles.smStrictReceiver.files >= 1 and .profiles.smStrictReceiver.variants == 2 * .profiles.smStrictReceiver.files
  and .profiles.smStrictReceiverSloppy.files >= 3 and .profiles.smStrictReceiverSloppy.variants == .profiles.smStrictReceiverSloppy.files
  and .profiles.smStrictSlots.files >= 3 and .profiles.smStrictSlots.variants == 2 * .profiles.smStrictSlots.files
  and .profiles.smStrictPut.files >= 1 and .profiles.smStrictPut.variants == 2 * .profiles.smStrictPut.files
  and .profiles.smStrictPutSloppy.files >= 1 and .profiles.smStrictPutSloppy.variants == .profiles.smStrictPutSloppy.files
  and .profiles.smStrictGet.files >= 1 and .profiles.smStrictGet.variants == 2 * .profiles.smStrictGet.files
  and .profiles.smStrictMethod.files >= 1 and .profiles.smStrictMethod.variants == 2 * .profiles.smStrictMethod.files
  and .profiles.smStrictBindings.files >= 2 and .profiles.smStrictBindings.variants == 2 * .profiles.smStrictBindings.files
  and .profiles.smStrictBindingsSloppy.files >= 1 and .profiles.smStrictBindingsSloppy.variants == .profiles.smStrictBindingsSloppy.files
  and .profiles.smStrictLength.files >= 1 and .profiles.smStrictLength.variants == 2 * .profiles.smStrictLength.files
  and .profiles.smStrictRebind.files >= 1 and .profiles.smStrictRebind.variants == 2 * .profiles.smStrictRebind.files
  and .profiles.smStrictEval.files >= 1 and .profiles.smStrictEval.variants == 2 * .profiles.smStrictEval.files
  and .profiles.smStrictOrigin.files >= 1 and .profiles.smStrictOrigin.variants == 2 * .profiles.smStrictOrigin.files
  and .profiles.stringReplaceMatrix.files >= 1 and .profiles.stringReplaceMatrix.variants == 2 * .profiles.stringReplaceMatrix.files
  and .profiles.smStrictGlobal.files >= 1 and .profiles.smStrictGlobal.variants == 2 * .profiles.smStrictGlobal.files
  and .profiles.smClassLoop.files >= 6 and .profiles.smClassLoop.variants == 2 * .profiles.smClassLoop.files
  and .profiles.smClassCatch.files >= 2 and .profiles.smClassCatch.variants == 2 * .profiles.smClassCatch.files
  and .profiles.smClassEval.files >= 4 and .profiles.smClassEval.variants == 2 * .profiles.smClassEval.files
  and .profiles.smClassArrow.files >= 3 and .profiles.smClassArrow.variants == 2 * .profiles.smClassArrow.files
  and .profiles.smClassStash.files >= 1 and .profiles.smClassStash.variants == 2 * .profiles.smClassStash.files
  and .profiles.smSuperDispatch.files >= 3 and .profiles.smSuperDispatch.variants == 2 * .profiles.smSuperDispatch.files
  and ([.differences.proofs[] | select(.profile == "smSuperOrder") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]]) ==
    [["test/staging/sm/class/superCallOrder.js","8988c3fb8a30d15fe593dc2889d5c1e6271e279d74838f11add6e43f436334db"]]
  and .profiles.smSuperProxy.files >= 1 and .profiles.smSuperProxy.variants == 2 * .profiles.smSuperProxy.files
  and .profiles.smSuperSyntax.files >= 1 and .profiles.smSuperSyntax.variants == 2 * .profiles.smSuperSyntax.files
  and .profiles.smSuperOnce.files >= 1 and .profiles.smSuperOnce.variants == 2 * .profiles.smSuperOnce.files
  and .profiles.smSuperSpread.files >= 2 and .profiles.smSuperSpread.variants == 2 * .profiles.smSuperSpread.files
  and .profiles.smClassReject.files >= 3 and .profiles.smClassReject.variants == 2 * .profiles.smClassReject.files
  and .profiles.smSuperRoute.files >= 1 and .profiles.smSuperRoute.variants == 2 * .profiles.smSuperRoute.files
  and .profiles.smFieldBinding.files >= 2 and .profiles.smFieldBinding.variants == 2 * .profiles.smFieldBinding.files
  and .profiles.smFieldBindingEval.files >= 2 and .profiles.smFieldBindingEval.variants == 2 * .profiles.smFieldBindingEval.files
  and .profiles.smClassEnvironments.files >= 1 and .profiles.smClassEnvironments.variants == 2 * .profiles.smClassEnvironments.files
  and .profiles.smTargetCall.files >= 1 and .profiles.smTargetCall.variants == 2 * .profiles.smTargetCall.files
  and .profiles.smTargetCallDynamic.files >= 1 and .profiles.smTargetCallDynamic.variants == 2 * .profiles.smTargetCallDynamic.files
  and .profiles.smTargetLexical.files >= 3 and .profiles.smTargetLexical.variants == 2 * .profiles.smTargetLexical.files
  and .profiles.smTargetArgs.files >= 1 and .profiles.smTargetArgs.variants == 2 * .profiles.smTargetArgs.files
  and .profiles.smTargetMethods.files >= 1 and .profiles.smTargetMethods.variants == 2 * .profiles.smTargetMethods.files
  and .profiles.smTargetDefaults.files >= 1 and .profiles.smTargetDefaults.variants == 2 * .profiles.smTargetDefaults.files
  and .profiles.smTargetRealm.files >= 1 and .profiles.smTargetRealm.variants == 2 * .profiles.smTargetRealm.files
  and .profiles.smArrayTarget.files >= 1 and .profiles.smArrayTarget.variants == 2 * .profiles.smArrayTarget.files
  and .profiles.smArraySubclass.files >= 1 and .profiles.smArraySubclass.variants == 2 * .profiles.smArraySubclass.files
  and .profiles.smClassDirect.files >= 4 and .profiles.smClassDirect.variants == 2 * .profiles.smClassDirect.files
  and .profiles.smSuperAccess.files >= 3 and .profiles.smSuperAccess.variants == 2 * .profiles.smSuperAccess.files
  and .profiles.smSuperDelete.files >= 2 and .profiles.smSuperDelete.variants == 2 * .profiles.smSuperDelete.files
  and .profiles.smSuperAbsent.files >= 3 and .profiles.smSuperAbsent.variants == 2 * .profiles.smSuperAbsent.files
  and .profiles.smSuperRefusal.files >= 1 and .profiles.smSuperRefusal.variants == 2 * .profiles.smSuperRefusal.files
  and .profiles.smSuperRefusalSloppy.files >= 1 and .profiles.smSuperRefusalSloppy.variants == .profiles.smSuperRefusalSloppy.files
  and .profiles.smSuperIteration.files >= 1 and .profiles.smSuperIteration.variants == 2 * .profiles.smSuperIteration.files
  and .profiles.smSuperUpdate.files >= 1 and .profiles.smSuperUpdate.variants == 2 * .profiles.smSuperUpdate.files
  and .profiles.smSuperPattern.files >= 1 and .profiles.smSuperPattern.variants == 2 * .profiles.smSuperPattern.files
  and .profiles.smSuperHome.files >= 1 and .profiles.smSuperHome.variants == 2 * .profiles.smSuperHome.files
  and .profiles.smSuperPrimitive.files >= 1 and .profiles.smSuperPrimitive.variants == 2 * .profiles.smSuperPrimitive.files
  and .profiles.smSuperSelect.files >= 2 and .profiles.smSuperSelect.variants == 2 * .profiles.smSuperSelect.files
  and ([.differences.proofs[] | select(.profile == "smSuperSequence") |
    select(.modes == ["sloppy","strict"] and (.audit | length) == 1) | [.path,.sha256]]) ==
    [["test/staging/sm/class/superPropOrdering.js","0b5d0010120def624d5eea23b5e169cfd7ae5dbaa60ba1d5f1596d661041a019"]]
  and .profiles.smSuperBypass.files >= 3 and .profiles.smSuperBypass.variants == 2 * .profiles.smSuperBypass.files
  and .profiles.smSuperEval.files >= 2 and .profiles.smSuperEval.variants == 2 * .profiles.smSuperEval.files
  and .profiles.smSuperDepth.files >= 1 and .profiles.smSuperDepth.variants == 2 * .profiles.smSuperDepth.files
  and .profiles.smSuperProxyChain.files >= 1 and .profiles.smSuperProxyChain.variants == 2 * .profiles.smSuperProxyChain.files
  and .profiles.smClassMembers.files >= 2 and .profiles.smClassMembers.variants == 2 * .profiles.smClassMembers.files
  and .profiles.smClassConstruct.files >= 2 and .profiles.smClassConstruct.variants == 2 * .profiles.smClassConstruct.files
  and .profiles.smClassOverwrite.files >= 1 and .profiles.smClassOverwrite.variants == 2 * .profiles.smClassOverwrite.files
  and .profiles.smClassLabels.files >= 1 and .profiles.smClassLabels.variants == 2 * .profiles.smClassLabels.files
  and .profiles.functionClassThrow.files >= 1 and .profiles.functionClassThrow.variants == 2 * .profiles.functionClassThrow.files
  and .profiles.functionClassThrowRealm.files == 2 and .profiles.functionClassThrowRealm.variants == 2 * .profiles.functionClassThrowRealm.files
  and .profiles.functionProxyThrow.files >= 1 and .profiles.functionProxyThrow.variants == 2 * .profiles.functionProxyThrow.files
  and .profiles.functionProxyThrowRealm.files >= 1 and .profiles.functionProxyThrowRealm.variants == 2 * .profiles.functionProxyThrowRealm.files
  and .profiles.smClassPrototype.files >= 1 and .profiles.smClassPrototype.variants == 2 * .profiles.smClassPrototype.files
  and .profiles.smClassInstalled.files >= 1 and .profiles.smClassInstalled.variants == 2 * .profiles.smClassInstalled.files
  and .profiles.functionEarlyEval.files >= 3 and .profiles.functionEarlyEval.variants == 2 * .profiles.functionEarlyEval.files
  and .profiles.functionEarlyEvalSloppy.files >= 2 and .profiles.functionEarlyEvalSloppy.variants == .profiles.functionEarlyEvalSloppy.files
  and .profiles.smClassProperty.files >= 2 and .profiles.smClassProperty.variants == 2 * .profiles.smClassProperty.files
  and .profiles.dateOffsetGrid.files >= 8 and .profiles.dateOffsetGrid.variants == 2 * .profiles.dateOffsetGrid.files
  and .profiles.smClassStrict.files >= 1 and .profiles.smClassStrict.variants == 2 * .profiles.smClassStrict.files
  and .profiles.smClassAccessorSyntax.files >= 1 and .profiles.smClassAccessorSyntax.variants == 2 * .profiles.smClassAccessorSyntax.files
  and .profiles.dateFieldThrow.files >= 2 and .profiles.dateFieldThrow.variants == 2 * .profiles.dateFieldThrow.files
  and .profiles.smClassText.files >= 1 and .profiles.smClassText.variants == 2 * .profiles.smClassText.files
  and .profiles.datePeerCopy.files >= 1 and .profiles.datePeerCopy.variants == 2 * .profiles.datePeerCopy.files
  and .profiles.smMethodYield.files >= 1 and .profiles.smMethodYield.variants == 2 * .profiles.smMethodYield.files
  and .profiles.smMethodLiteral.files >= 1 and .profiles.smMethodLiteral.variants == 2 * .profiles.smMethodLiteral.files
  and .profiles.smClassHeritage.files >= 1 and .profiles.smClassHeritage.variants == 2 * .profiles.smClassHeritage.files
  and .profiles.smClassBound.files >= 1 and .profiles.smClassBound.variants == 2 * .profiles.smClassBound.files
  and .profiles.smClassBuiltins.files >= 1 and .profiles.smClassBuiltins.variants == 2 * .profiles.smClassBuiltins.files
  and .profiles.smTypedDetach.files >= 3 and .profiles.smTypedDetach.variants == 2 * .profiles.smTypedDetach.files
  and .profiles.smTypedSearch.files >= 2 and .profiles.smTypedSearch.variants == 2 * .profiles.smTypedSearch.files
  and .profiles.smTypedBuffer.files >= 2 and .profiles.smTypedBuffer.variants == 2 * .profiles.smTypedBuffer.files
  and .profiles.dateDefaultRows.files >= 1 and .profiles.dateDefaultRows.variants == 2 * .profiles.dateDefaultRows.files
  and .profiles.smTypedCoerce.files >= 1 and .profiles.smTypedCoerce.variants == 2 * .profiles.smTypedCoerce.files
  and .profiles.smTypedFill.files >= 1 and .profiles.smTypedFill.variants == 2 * .profiles.smTypedFill.files
  and .profiles.smTypedReplace.files >= 1 and .profiles.smTypedReplace.variants == 2 * .profiles.smTypedReplace.files
  and .profiles.smTypedSet.files >= 1 and .profiles.smTypedSet.variants == 2 * .profiles.smTypedSet.files
  and .profiles.smTypedSetDetach.files >= 1 and .profiles.smTypedSetDetach.variants == 2 * .profiles.smTypedSetDetach.files
  and .profiles.smTypedPoison.files >= 2 and .profiles.smTypedPoison.variants == 2 * .profiles.smTypedPoison.files
  and .profiles.smTypedShell.files >= 2 and .profiles.smTypedShell.variants == 2 * .profiles.smTypedShell.files
  and .profiles.smTypedEntry.files >= 2 and .profiles.smTypedEntry.variants == 2 * .profiles.smTypedEntry.files
  and .profiles.smTypedEmpty.files >= 1 and .profiles.smTypedEmpty.variants == 2 * .profiles.smTypedEmpty.files
  and .profiles.smTypedAccessor.files >= 1 and .profiles.smTypedAccessor.variants == 2 * .profiles.smTypedAccessor.files
  and .profiles.smTypedAccessorRealm.files >= 1 and .profiles.smTypedAccessorRealm.variants == 2 * .profiles.smTypedAccessorRealm.files
  and .profiles.smTypedOwn.files >= 1 and .profiles.smTypedOwn.variants == 2 * .profiles.smTypedOwn.files
  and .profiles.smTypedClone.files >= 1 and .profiles.smTypedClone.variants == 2 * .profiles.smTypedClone.files
  and .profiles.smTypedForeign.files >= 1 and .profiles.smTypedForeign.variants == 2 * .profiles.smTypedForeign.files
  and .profiles.smTypedWrap.files >= 1 and .profiles.smTypedWrap.variants == 2 * .profiles.smTypedWrap.files
  and .profiles.smTypedAcross.files >= 1 and .profiles.smTypedAcross.variants == 2 * .profiles.smTypedAcross.files
  and .profiles.smTypedCompare.files >= 1 and .profiles.smTypedCompare.variants == 2 * .profiles.smTypedCompare.files
  and .profiles.smTypedBridge.files >= 1 and .profiles.smTypedBridge.variants == 2 * .profiles.smTypedBridge.files
  and .profiles.smTypedSorted.files >= 1 and .profiles.smTypedSorted.variants == 2 * .profiles.smTypedSorted.files
  and .profiles.smTypedOffset.files >= 1 and .profiles.smTypedOffset.variants == 2 * .profiles.smTypedOffset.files
  and .profiles.smTypedPoisonBuffer.files >= 1 and .profiles.smTypedPoisonBuffer.variants == 2 * .profiles.smTypedPoisonBuffer.files
  and .profiles.smTypedTies.files >= 1 and .profiles.smTypedTies.variants == 2 * .profiles.smTypedTies.files
  and .profiles.smTypedShadow.files >= 1 and .profiles.smTypedShadow.variants == 2 * .profiles.smTypedShadow.files
  and .profiles.smTypedWalk.files >= 3 and .profiles.smTypedWalk.variants == 2 * .profiles.smTypedWalk.files
  and .profiles.smTypedEnd.files >= 1 and .profiles.smTypedEnd.variants == 2 * .profiles.smTypedEnd.files
  and .profiles.smTypedIncludes.files >= 1 and .profiles.smTypedIncludes.variants == 2 * .profiles.smTypedIncludes.files
  and .profiles.smTypedFind.files >= 2 and .profiles.smTypedFind.variants == 2 * .profiles.smTypedFind.files
  and .profiles.smTypedRelative.files >= 1 and .profiles.smTypedRelative.variants == 2 * .profiles.smTypedRelative.files
  and .profiles.smTypedReverse.files >= 1 and .profiles.smTypedReverse.variants == 2 * .profiles.smTypedReverse.files
  and .profiles.smTypedLocate.files >= 1 and .profiles.smTypedLocate.variants == 2 * .profiles.smTypedLocate.files
  and .profiles.smTypedSpecies.files >= 1 and .profiles.smTypedSpecies.variants == 2 * .profiles.smTypedSpecies.files
  and .profiles.generatorResource.files >= 1 and .profiles.generatorResource.variants == 2 * .profiles.generatorResource.files
  and .profiles.asyncGeneratorResource.files >= 3 and .profiles.asyncGeneratorResource.variants == 2 * .profiles.asyncGeneratorResource.files
  and .profiles.asyncDisposeSurface.files >= 2 and .profiles.asyncDisposeSurface.variants == 2 * .profiles.asyncDisposeSurface.files
  and .profiles.asyncDisposeDescriptor.files >= 3 and .profiles.asyncDisposeDescriptor.variants == 2 * .profiles.asyncDisposeDescriptor.files
  and .profiles.asyncDisposeReturn.files >= 3 and .profiles.asyncDisposeReturn.variants == 2 * .profiles.asyncDisposeReturn.files
  and .profiles.keyedResume.files >= 16 and .profiles.keyedResume.variants == 2 * .profiles.keyedResume.files
  and .profiles.keyedResumeMetadata.files >= 6 and .profiles.keyedResumeMetadata.variants == 2 * .profiles.keyedResumeMetadata.files
  and .profiles.annexAlias.files >= 3 and .profiles.annexAlias.variants == 2 * .profiles.annexAlias.files
  and .profiles.annexDateBrand.files >= 2 and .profiles.annexDateBrand.variants == 2 * .profiles.annexDateBrand.files
  and .profiles.annexDateYear.files >= 6 and .profiles.annexDateYear.variants == 2 * .profiles.annexDateYear.files
  and ([.differences.proofs[] | select(.profile == "annexDateHook")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "regExpBufferForms" and .modes == ["sloppy","strict"])] | length) == 2
  and ([.differences.proofs[] | select(.profile == "regExpBufferStart" and .modes == ["sloppy","strict"])] | length) == 2
  and ([.differences.proofs[] | select(.profile == "regExpBufferEnd" and .modes == ["sloppy","strict"])] | length) == 2
  and ([.differences.proofs[] | select(.profile == "regExpBufferFinal" and .modes == ["sloppy","strict"])] | length) == 2
  and ([.differences.proofs[] | select(.profile == "regExpLegacyForeign")] | length) == 6
  and ([.differences.proofs[] | select(.profile == "regExpLegacyDerived")] | length) == 6
  and ([.differences.proofs[] | select(.profile == "regExpLegacyDescriptor")] | length) == 5
  and ([.differences.proofs[] | select(.profile == "regExpLegacyDirect")] | length) == 6
  and ([.differences.proofs[] | select(.profile == "regExpLegacyCompileForeign")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "regExpLegacyCompileDerived")] | length) == 1
  and .profiles.regExpLegacyDescriptor.files == 1 and .profiles.regExpLegacyDescriptor.variants == 2
  and .profiles.annexDateHook.files >= 2 and .profiles.annexDateHook.variants == 2 * .profiles.annexDateHook.files
  and .profiles.annexDateThrow.files >= 1 and .profiles.annexDateThrow.variants == 2 * .profiles.annexDateThrow.files
  and .profiles.annexMethods.files >= 56 and .profiles.annexMethods.variants == 2 * .profiles.annexMethods.files
  and .profiles.annexConstructors.files >= 16 and .profiles.annexConstructors.variants == 2 * .profiles.annexConstructors.files
  and .profiles.temporalAlias.files >= 26 and .profiles.temporalAlias.variants == 2 * .profiles.temporalAlias.files
  and .profiles.temporalFault.files >= 16 and .profiles.temporalFault.variants == 2 * .profiles.temporalFault.files
  and .profiles.temporalMerge.files >= 60 and .profiles.temporalMerge.variants == 2 * .profiles.temporalMerge.files
  and .profiles.temporalDay.files >= 84 and .profiles.temporalDay.variants == 2 * .profiles.temporalDay.files
  and .profiles.temporalEnd.files >= 18 and .profiles.temporalEnd.variants == 2 * .profiles.temporalEnd.files
  and .profiles.temporalSeries.files >= 6 and .profiles.temporalSeries.variants == 2 * .profiles.temporalSeries.files
  and .profiles.temporalChain.files >= 52 and .profiles.temporalChain.variants == 2 * .profiles.temporalChain.files
  and .profiles.temporalBoundary.files >= 96 and .profiles.temporalBoundary.variants == 2 * .profiles.temporalBoundary.files
  and .profiles.temporalCycle.files >= 52 and .profiles.temporalCycle.variants == 2 * .profiles.temporalCycle.files
  and .profiles.temporalSpan.files >= 16 and .profiles.temporalSpan.variants == 2 * .profiles.temporalSpan.files
  and .profiles.temporalYearTable.files >= 12 and .profiles.temporalYearTable.variants == 2 * .profiles.temporalYearTable.files
  and .profiles.temporalFrom.files >= 32 and .profiles.temporalFrom.variants == 2 * .profiles.temporalFrom.files
  and .profiles.temporalMoveISO.files == 6 and .profiles.temporalMoveISO.variants == 12
  and .profiles.temporalMoveDate.files >= 108 and .profiles.temporalMoveDate.variants == 2 * .profiles.temporalMoveDate.files
  and .profiles.temporalMoveTime.files >= 108 and .profiles.temporalMoveTime.variants == 2 * .profiles.temporalMoveTime.files
  and .profiles.temporalMoveZoned.files >= 108 and .profiles.temporalMoveZoned.variants == 2 * .profiles.temporalMoveZoned.files
  and .profiles.temporalMoveMonth.files >= 74 and .profiles.temporalMoveMonth.variants == 2 * .profiles.temporalMoveMonth.files
  and .profiles.temporalOrdinal.files >= 24 and .profiles.temporalOrdinal.variants == 2 * .profiles.temporalOrdinal.files
  and .profiles.temporalRows.files >= 12 and .profiles.temporalRows.variants == 2 * .profiles.temporalRows.files
  and .profiles.temporalInterval.files == 6 and .profiles.temporalInterval.variants == 12
  and .profiles.temporalDistance.files >= 24 and .profiles.temporalDistance.variants == 2 * .profiles.temporalDistance.files
  and .profiles.temporalPairDate.files >= 20 and .profiles.temporalPairDate.variants == 2 * .profiles.temporalPairDate.files
  and .profiles.temporalPairTime.files >= 20 and .profiles.temporalPairTime.variants == 2 * .profiles.temporalPairTime.files
  and .profiles.temporalPairMonth.files >= 20 and .profiles.temporalPairMonth.variants == 2 * .profiles.temporalPairMonth.files
  and .profiles.temporalPairZoned.files >= 20 and .profiles.temporalPairZoned.variants == 2 * .profiles.temporalPairZoned.files
  and .profiles.temporalWrap.files >= 90 and .profiles.temporalWrap.variants == 2 * .profiles.temporalWrap.files
  and .profiles.temporalMatrixDate.files >= 46 and .profiles.temporalMatrixDate.variants == 2 * .profiles.temporalMatrixDate.files
  and .profiles.temporalMatrixTime.files >= 46 and .profiles.temporalMatrixTime.variants == 2 * .profiles.temporalMatrixTime.files
  and .profiles.temporalMatrixZoned.files >= 46 and .profiles.temporalMatrixZoned.variants == 2 * .profiles.temporalMatrixZoned.files
  and .profiles.temporalMatrixMonth.files >= 36 and .profiles.temporalMatrixMonth.variants == 2 * .profiles.temporalMatrixMonth.files
  and .profiles.temporalMonth.files >= 44 and .profiles.temporalMonth.variants == 2 * .profiles.temporalMonth.files
  and .profiles.iteratorLocate.files >= 4 and .profiles.iteratorLocate.variants == 2 * .profiles.iteratorLocate.files
  and .profiles.withCapture.files >= 14 and .profiles.withCapture.variants == .profiles.withCapture.files
  and .profiles.withCaptureEval.files >= 1 and .profiles.withCaptureEval.variants == .profiles.withCaptureEval.files
  and .profiles.regExpIndexView.files >= 4 and .profiles.regExpIndexView.variants == 2 * .profiles.regExpIndexView.files
  and .profiles.asyncIteratorCopy.files >= 14 and .profiles.asyncIteratorCopy.variants == 2 * .profiles.asyncIteratorCopy.files
  and .profiles.asyncIteratorCopyValues.files >= 4 and .profiles.asyncIteratorCopyValues.variants == 2 * .profiles.asyncIteratorCopyValues.files
  and .profiles.withStatement.files >= 3 and .profiles.withStatement.variants == .profiles.withStatement.files
  and .profiles.withConstructorRejected.files >= 2 and .profiles.withConstructorRejected.variants == .profiles.withConstructorRejected.files
  and .profiles.withConstructorStrict.files >= 1 and .profiles.withConstructorStrict.variants == .profiles.withConstructorStrict.files
  and .profiles.regExpTemplate.files >= 7 and .profiles.regExpTemplate.variants == 2 * .profiles.regExpTemplate.files
  and .profiles.withTyped.files >= 1 and .profiles.withTyped.variants == .profiles.withTyped.files
  and .profiles.regExpAlternative.files >= 3 and .profiles.regExpAlternative.variants == 2 * .profiles.regExpAlternative.files
  and .profiles.variableFrame.files >= 3 and .profiles.variableFrame.variants == 2 * .profiles.variableFrame.files
  and .profiles.statementTrail.files >= 2 and .profiles.statementTrail.variants == 2 * .profiles.statementTrail.files
  and .profiles.statementTrailSloppy.files >= 1 and .profiles.statementTrailSloppy.variants == .profiles.statementTrailSloppy.files
  and .profiles.regExpArrow.files >= 2 and .profiles.regExpArrow.variants == 2 * .profiles.regExpArrow.files
  and .profiles.asyncIteratorReject.files >= 11 and .profiles.asyncIteratorReject.variants == 2 * .profiles.asyncIteratorReject.files
  and .profiles.asyncIteratorClose.files >= 10 and .profiles.asyncIteratorClose.variants == 2 * .profiles.asyncIteratorClose.files
  and .profiles.asyncIteratorWait.files >= 1 and .profiles.asyncIteratorWait.variants == 2 * .profiles.asyncIteratorWait.files
  and .profiles.expressionEval.files >= 2 and .profiles.expressionEval.variants == 2 * .profiles.expressionEval.files
  and .profiles.regExpShadow.files >= 3 and .profiles.regExpShadow.variants == 2 * .profiles.regExpShadow.files
  and .profiles.annexCatch.files >= 5 and .profiles.annexCatch.variants == 2 * .profiles.annexCatch.files
  and .profiles.asyncIteratorThenable.files >= 13 and .profiles.asyncIteratorThenable.variants == 2 * .profiles.asyncIteratorThenable.files
  and .profiles.asyncIteratorThenableValues.files >= 2 and .profiles.asyncIteratorThenableValues.variants == 2 * .profiles.asyncIteratorThenableValues.files
  and .profiles.asyncIteratorFinally.files >= 1 and .profiles.asyncIteratorFinally.variants == 2 * .profiles.asyncIteratorFinally.files
  and .profiles.regExpIdentifierError.files >= 2 and .profiles.regExpIdentifierError.variants == 2 * .profiles.regExpIdentifierError.files
  and .profiles.annexForIn.files >= 1 and .profiles.annexForIn.variants == .profiles.annexForIn.files
  and .profiles.annexLabel.files >= 1 and .profiles.annexLabel.variants == .profiles.annexLabel.files
  and .profiles.regExpNameAccess.files >= 2 and .profiles.regExpNameAccess.variants == 2 * .profiles.regExpNameAccess.files
  and .profiles.asyncIteratorMap.files >= 6 and .profiles.asyncIteratorMap.variants == 2 * .profiles.asyncIteratorMap.files
  and .profiles.asyncIteratorMapCounter.files >= 2 and .profiles.asyncIteratorMapCounter.variants == 2 * .profiles.asyncIteratorMapCounter.files
  and .profiles.asyncIteratorMapValues.files >= 2 and .profiles.asyncIteratorMapValues.variants == 2 * .profiles.asyncIteratorMapValues.files
  and .profiles.annexEval.files >= 168 and .profiles.annexEval.variants == .profiles.annexEval.files
  and .profiles.regExpNameMatch.files >= 2 and .profiles.regExpNameMatch.variants == 2 * .profiles.regExpNameMatch.files
  and .profiles.asyncIteratorConstruct.files >= 7 and .profiles.asyncIteratorConstruct.variants == 2 * .profiles.asyncIteratorConstruct.files
  and .profiles.asyncIteratorConstructValues.files >= 2 and .profiles.asyncIteratorConstructValues.variants == 2 * .profiles.asyncIteratorConstructValues.files
  and .profiles.annexConflict.files >= 144 and .profiles.annexConflict.variants == .profiles.annexConflict.files
  and .profiles.annexBinding.files >= 64 and .profiles.annexBinding.variants == .profiles.annexBinding.files
  and .profiles.annexClosure.files >= 24 and .profiles.annexClosure.variants == .profiles.annexClosure.files
  and .profiles.asyncIteratorThis.files >= 1 and .profiles.asyncIteratorThis.variants == 2 * .profiles.asyncIteratorThis.files
  and .profiles.asyncIteratorThisSloppy.files >= 2 and .profiles.asyncIteratorThisSloppy.variants == .profiles.asyncIteratorThisSloppy.files
  and .profiles.asyncIteratorThisStrict.files >= 2 and .profiles.asyncIteratorThisStrict.variants == .profiles.asyncIteratorThisStrict.files
  and .profiles.regExpTrack.files >= 1 and .profiles.regExpTrack.variants == 2 * .profiles.regExpTrack.files
  and .profiles.annexOverwrite.files >= 16 and .profiles.annexOverwrite.variants == .profiles.annexOverwrite.files
  and .profiles.asyncIteratorObserve.files >= 8 and .profiles.asyncIteratorObserve.variants == 2 * .profiles.asyncIteratorObserve.files
  and .profiles.regExpGroupView.files >= 2 and .profiles.regExpGroupView.variants == 2 * .profiles.regExpGroupView.files
  and .profiles.annexProperty.files >= 48 and .profiles.annexProperty.variants == .profiles.annexProperty.files
  and .profiles.asyncIteratorNames.files >= 1 and .profiles.asyncIteratorNames.variants == 2 * .profiles.asyncIteratorNames.files
  and .profiles.regExpNameReplace.files >= 1 and .profiles.regExpNameReplace.variants == 2 * .profiles.regExpNameReplace.files
  and .profiles.temporalNow.files >= 15 and .profiles.temporalNow.variants == 2 * .profiles.temporalNow.files
  and .profiles.asyncIteratorIsolation.files >= 2 and .profiles.asyncIteratorIsolation.variants == 2 * .profiles.asyncIteratorIsolation.files
  and .profiles.annexResolution.files >= 4 and .profiles.annexResolution.variants == .profiles.annexResolution.files
  and .profiles.annexRealm.files >= 1 and .profiles.annexRealm.variants == 2 * .profiles.annexRealm.files
  and .profiles.asyncIteratorTwin.files >= 1 and .profiles.asyncIteratorTwin.variants == 2 * .profiles.asyncIteratorTwin.files
  and .profiles.regExpShield.files >= 1 and .profiles.regExpShield.variants == 2 * .profiles.regExpShield.files;

def functionsAndEnvironments:
  .profiles.functionAccess.files >= 13 and .profiles.functionAccess.variants == 2 * .profiles.functionAccess.files
  and .profiles.functionAccessStrict.files >= 9 and .profiles.functionAccessStrict.variants == .profiles.functionAccessStrict.files
  and .profiles.functionAccessSloppy.files >= 14 and .profiles.functionAccessSloppy.variants == .profiles.functionAccessSloppy.files
  and .profiles.asyncIteratorProxy.files >= 1 and .profiles.asyncIteratorProxy.variants == 2 * .profiles.asyncIteratorProxy.files
  and .profiles.temporalZone.files >= 22 and .profiles.temporalZone.variants == 2 * .profiles.temporalZone.files
  and .profiles.regExpSweep.files >= 2 and .profiles.regExpSweep.variants == 2 * .profiles.regExpSweep.files
  and .profiles.methodBuiltin.files >= 3 and .profiles.methodBuiltin.variants == 2 * .profiles.methodBuiltin.files
  and .profiles.methodBuiltin26.files >= 3 and .profiles.methodBuiltin26.variants == 2 * .profiles.methodBuiltin26.files
  and .profiles.regExpPunctuation.files >= 1 and .profiles.regExpPunctuation.variants == 2 * .profiles.regExpPunctuation.files
  and .profiles.temporalZoneWrong.files >= 4 and .profiles.temporalZoneWrong.variants == 2 * .profiles.temporalZoneWrong.files
  and .profiles.ordinaryNew.files >= 13 and .profiles.ordinaryNew.variants == 2 * .profiles.ordinaryNew.files
  and .profiles.ordinaryNewProperty.files >= 2 and .profiles.ordinaryNewProperty.variants == 2 * .profiles.ordinaryNewProperty.files
  and .profiles.temporalOverride.files >= 1 and .profiles.temporalOverride.variants == 2 * .profiles.temporalOverride.files
  and .profiles.arrayOf.files >= 10 and .profiles.arrayOf.variants == 2 * .profiles.arrayOf.files
  and .profiles.arrayOfHelper.files >= 1 and .profiles.arrayOfHelper.variants == 2 * .profiles.arrayOfHelper.files
  and .profiles.regExpNest.files >= 2 and .profiles.regExpNest.variants == 2 * .profiles.regExpNest.files
  and .profiles.ordinaryReturn.files >= 16 and .profiles.ordinaryReturn.variants == 2 * .profiles.ordinaryReturn.files
  and .profiles.ordinaryReturnSloppy.files >= 1 and .profiles.ordinaryReturnSloppy.variants == .profiles.ordinaryReturnSloppy.files
  and .profiles.temporalRegion.files >= 3 and .profiles.temporalRegion.variants == 2 * .profiles.temporalRegion.files
  and .profiles.arrayLocked.files >= 2 and .profiles.arrayLocked.variants == 2 * .profiles.arrayLocked.files
  and .profiles.arrayLockedStrict.files >= 1 and .profiles.arrayLockedStrict.variants == .profiles.arrayLockedStrict.files
  and .profiles.arrayLockedSloppy.files >= 1 and .profiles.arrayLockedSloppy.variants == .profiles.arrayLockedSloppy.files
  and .profiles.regExpSpace.files >= 2 and .profiles.regExpSpace.variants == 2 * .profiles.regExpSpace.files
  and .profiles.ordinaryAlias.files >= 15 and .profiles.ordinaryAlias.variants == 2 * .profiles.ordinaryAlias.files
  and .profiles.ordinaryAliasSloppy.files >= 2 and .profiles.ordinaryAliasSloppy.variants == .profiles.ordinaryAliasSloppy.files
  and .profiles.arraySize.files >= 2 and .profiles.arraySize.variants == 2 * .profiles.arraySize.files
  and .profiles.arraySizeRealm.files >= 1 and .profiles.arraySizeRealm.variants == 2 * .profiles.arraySizeRealm.files
  and .profiles.arraySizeOrder.files >= 1 and .profiles.arraySizeOrder.variants == 2 * .profiles.arraySizeOrder.files
  and .profiles.arraySizeOrderHints.files >= 1 and .profiles.arraySizeOrderHints.variants == 2 * .profiles.arraySizeOrderHints.files
  and .profiles.ordinaryResolution.files >= 21 and .profiles.ordinaryResolution.variants == 2 * .profiles.ordinaryResolution.files
  and .profiles.ordinaryResolutionSloppy.files >= 3 and .profiles.ordinaryResolutionSloppy.variants == .profiles.ordinaryResolutionSloppy.files
  and .profiles.regExpSpaceLoop.files >= 1 and .profiles.regExpSpaceLoop.variants == 2 * .profiles.regExpSpaceLoop.files
  and .profiles.arrayPrimitive.files >= 2 and .profiles.arrayPrimitive.variants == 2 * .profiles.arrayPrimitive.files
  and .profiles.regExpSetAlias.files >= 3 and .profiles.regExpSetAlias.variants == 2 * .profiles.regExpSetAlias.files
  and .profiles.arraySequence.files >= 3 and .profiles.arraySequence.variants == 2 * .profiles.arraySequence.files
  and .profiles.arraySequenceConstructor.files >= 1 and .profiles.arraySequenceConstructor.variants == 2 * .profiles.arraySequenceConstructor.files
  and .profiles.temporalSubclass.files >= 45 and .profiles.temporalSubclass.variants == 2 * .profiles.temporalSubclass.files
  and .profiles.ordinaryArgumentsSloppy.files >= 16 and .profiles.ordinaryArgumentsSloppy.variants == .profiles.ordinaryArgumentsSloppy.files
  and .profiles.ordinaryArguments.files >= 8 and .profiles.ordinaryArguments.variants == 2 * .profiles.ordinaryArguments.files
  and .profiles.arrayThis.files >= 6 and .profiles.arrayThis.variants == 2 * .profiles.arrayThis.files
  and .profiles.arrayThisSloppy.files >= 15 and .profiles.arrayThisSloppy.variants == .profiles.arrayThisSloppy.files
  and .profiles.regExpLexicalMatch.files >= 1 and .profiles.regExpLexicalMatch.variants == 2 * .profiles.regExpLexicalMatch.files
  and .profiles.ordinaryCompute.files >= 12 and .profiles.ordinaryCompute.variants == 2 * .profiles.ordinaryCompute.files
  and .profiles.intlProperty.files >= 150 and .profiles.intlProperty.variants == 2 * .profiles.intlProperty.files
  and .profiles.arrayPrepare.files >= 14 and .profiles.arrayPrepare.variants == 2 * .profiles.arrayPrepare.files
  and .profiles.regExpWide.files >= 1 and .profiles.regExpWide.variants == 2 * .profiles.regExpWide.files
  and .profiles.intlSurface.files >= 34 and .profiles.intlSurface.variants == 2 * .profiles.intlSurface.files
  and .profiles.ordinaryWithSloppy.files >= 12 and .profiles.ordinaryWithSloppy.variants == .profiles.ordinaryWithSloppy.files
  and .profiles.arrayEffects.files >= 21 and .profiles.arrayEffects.variants == 2 * .profiles.arrayEffects.files
  and .profiles.regExpBehind.files >= 2 and .profiles.regExpBehind.variants == 2 * .profiles.regExpBehind.files
  and .profiles.ordinaryDynamicStrict.files >= 2 and .profiles.ordinaryDynamicStrict.variants == .profiles.ordinaryDynamicStrict.files
  and .profiles.ordinaryDynamicSloppy.files >= 5 and .profiles.ordinaryDynamicSloppy.variants == .profiles.ordinaryDynamicSloppy.files
  and .profiles.ordinaryDynamic.files >= 1 and .profiles.ordinaryDynamic.variants == 2 * .profiles.ordinaryDynamic.files
  and .profiles.intlConstruction.files >= 21 and .profiles.intlConstruction.variants == 2 * .profiles.intlConstruction.files
  and .profiles.intlConstructionHelper.files >= 1 and .profiles.intlConstructionHelper.variants == 2 * .profiles.intlConstructionHelper.files
  and .profiles.intlTag.files >= 17 and .profiles.intlTag.variants == 2 * .profiles.intlTag.files
  and .profiles.intlPrototypeData.files >= 1 and .profiles.intlPrototypeData.variants == 2 * .profiles.intlPrototypeData.files
  and .profiles.intlTarget.files >= 2 and .profiles.intlTarget.variants == 2 * .profiles.intlTarget.files
  and .profiles.intlTargetRealm.files >= 10 and .profiles.intlTargetRealm.variants == 2 * .profiles.intlTargetRealm.files
  and .profiles.intlOptions.files >= 12 and .profiles.intlOptions.variants == 2 * .profiles.intlOptions.files
  and .profiles.intlOptionsPlural.files >= 1 and .profiles.intlOptionsPlural.variants == 2 * .profiles.intlOptionsPlural.files
  and .profiles.intlConversion.files >= 7 and .profiles.intlConversion.variants == 2 * .profiles.intlConversion.files
  and .profiles.intlReject.files >= 24 and .profiles.intlReject.variants == 2 * .profiles.intlReject.files
  and .profiles.intlOrder.files >= 4 and .profiles.intlOrder.variants == 2 * .profiles.intlOrder.files
  and .profiles.intlOrderObserver.files >= 3 and .profiles.intlOrderObserver.variants == 2 * .profiles.intlOrderObserver.files
  and .profiles.intlOrderObserverPlural.files >= 1 and .profiles.intlOrderObserverPlural.variants == 2 * .profiles.intlOrderObserverPlural.files
  and .profiles.intlChoice.files >= 6 and .profiles.intlChoice.variants == 2 * .profiles.intlChoice.files
  and .profiles.intlDisplay.files >= 6 and .profiles.intlDisplay.variants == 2 * .profiles.intlDisplay.files
  and .profiles.intlResolved.files >= 5 and .profiles.intlResolved.variants == 2 * .profiles.intlResolved.files
  and .profiles.intlDisplayErrors.files >= 5 and .profiles.intlDisplayErrors.variants == 2 * .profiles.intlDisplayErrors.files
  and .profiles.intlLocaleErrors.files >= 8 and .profiles.intlLocaleErrors.variants == 2 * .profiles.intlLocaleErrors.files
  and .profiles.intlLanguageTags.files >= 7 and .profiles.intlLanguageTags.variants == 2 * .profiles.intlLanguageTags.files
  and .profiles.intlLanguageTagsTable.files >= 4 and .profiles.intlLanguageTagsTable.variants == 2 * .profiles.intlLanguageTagsTable.files
  and .profiles.intlLocaleRange.files >= 9 and .profiles.intlLocaleRange.variants == 2 * .profiles.intlLocaleRange.files
  and .profiles.intlLocaleRangeWeek.files >= 1 and .profiles.intlLocaleRangeWeek.variants == 2 * .profiles.intlLocaleRangeWeek.files
  and .profiles.intlSupportedEmpty.files >= 10 and .profiles.intlSupportedEmpty.variants == 2 * .profiles.intlSupportedEmpty.files
  and .profiles.intlSupportedEmptyArray.files >= 2 and .profiles.intlSupportedEmptyArray.variants == 2 * .profiles.intlSupportedEmptyArray.files
  and .profiles.intlRelative.files >= 6 and .profiles.intlRelative.variants == 2 * .profiles.intlRelative.files
  and .profiles.intlRelativeMatch.files >= 4 and .profiles.intlRelativeMatch.variants == 2 * .profiles.intlRelativeMatch.files
  and .profiles.intlCanonical.files >= 1 and .profiles.intlCanonical.variants == 2 * .profiles.intlCanonical.files
  and .profiles.intlCanonicalArray.files >= 3 and .profiles.intlCanonicalArray.variants == 2 * .profiles.intlCanonicalArray.files
  and .profiles.intlCanonicalEffects.files >= 3 and .profiles.intlCanonicalEffects.variants == 2 * .profiles.intlCanonicalEffects.files
  and .profiles.intlCanonicalEffectsArray.files >= 2 and .profiles.intlCanonicalEffectsArray.variants == 2 * .profiles.intlCanonicalEffectsArray.files
  and .profiles.intlCanonicalReturn.files >= 1 and .profiles.intlCanonicalReturn.variants == 2 * .profiles.intlCanonicalReturn.files
  and .profiles.intlCanonicalReturnArray.files >= 1 and .profiles.intlCanonicalReturnArray.variants == 2 * .profiles.intlCanonicalReturnArray.files
  and .profiles.intlCanonicalReturnProperty.files >= 1 and .profiles.intlCanonicalReturnProperty.variants == 2 * .profiles.intlCanonicalReturnProperty.files
  and .profiles.intlSupportedLists.files >= 4 and .profiles.intlSupportedLists.variants == 2 * .profiles.intlSupportedLists.files
  and .profiles.intlSupportedDefault.files >= 4 and .profiles.intlSupportedDefault.variants == 2 * .profiles.intlSupportedDefault.files
  and .profiles.intlSupportedOptions.files >= 1 and .profiles.intlSupportedOptions.variants == 2 * .profiles.intlSupportedOptions.files
  and .profiles.intlTaintedIndex.files >= 4 and .profiles.intlTaintedIndex.variants == 2 * .profiles.intlTaintedIndex.files
  and .profiles.intlIterable.files >= 13 and .profiles.intlIterable.variants == 2 * .profiles.intlIterable.files
  and .profiles.intlIterableArray.files >= 1 and .profiles.intlIterableArray.variants == 2 * .profiles.intlIterableArray.files
  and .profiles.intlLegacy.files >= 6 and .profiles.intlLegacy.variants == 2 * .profiles.intlLegacy.files
  and .profiles.intlFallback.files >= 5 and .profiles.intlFallback.variants == 2 * .profiles.intlFallback.files
  and .profiles.intlFallbackProperty.files >= 2 and .profiles.intlFallbackProperty.variants == 2 * .profiles.intlFallbackProperty.files
  and .profiles.intlSegments.files >= 3 and .profiles.intlSegments.variants == 2 * .profiles.intlSegments.files
  and .profiles.intlSegmentsProperty.files >= 2 and .profiles.intlSegmentsProperty.variants == 2 * .profiles.intlSegmentsProperty.files
  and .profiles.intlSegmentIndex.files >= 2 and .profiles.intlSegmentIndex.variants == 2 * .profiles.intlSegmentIndex.files
  and .profiles.intlPoisonTarget.files >= 2 and .profiles.intlPoisonTarget.variants == 2 * .profiles.intlPoisonTarget.files
  and .profiles.intlInstance.files >= 5 and .profiles.intlInstance.variants == 2 * .profiles.intlInstance.files
  and .profiles.intlLocaleLength.files >= 2 and .profiles.intlLocaleLength.variants == 2 * .profiles.intlLocaleLength.files
  and .profiles.intlLocaleLengthArray.files >= 1 and .profiles.intlLocaleLengthArray.variants == 2 * .profiles.intlLocaleLengthArray.files
  and .profiles.intlResultOrder.files >= 4 and .profiles.intlResultOrder.variants == 2 * .profiles.intlResultOrder.files
  and .profiles.intlResultOrderExtensions.files >= 1 and .profiles.intlResultOrderExtensions.variants == 2 * .profiles.intlResultOrderExtensions.files
  and .profiles.intlResultOrderMatched.files >= 4 and .profiles.intlResultOrderMatched.variants == 2 * .profiles.intlResultOrderMatched.files
  and .profiles.intlResultOrderNotation.files >= 1 and .profiles.intlResultOrderNotation.variants == 2 * .profiles.intlResultOrderNotation.files
  and .profiles.intlRangeErrors.files >= 17 and .profiles.intlRangeErrors.variants == 2 * .profiles.intlRangeErrors.files
  and .profiles.intlReceiverCalls.files >= 14 and .profiles.intlReceiverCalls.variants == 2 * .profiles.intlReceiverCalls.files
  and .profiles.intlInvalidOptions.files >= 12 and .profiles.intlInvalidOptions.variants == 2 * .profiles.intlInvalidOptions.files
  and .profiles.intlUnboundMethods.files >= 8 and .profiles.intlUnboundMethods.variants == 2 * .profiles.intlUnboundMethods.files
  and .profiles.intlDateErrors.files >= 4 and .profiles.intlDateErrors.variants == 2 * .profiles.intlDateErrors.files
  and .profiles.intlAvailable.files >= 8 and .profiles.intlAvailable.variants == 2 * .profiles.intlAvailable.files
  and .profiles.intlAvailableHelper.files >= 2 and .profiles.intlAvailableHelper.variants == 2 * .profiles.intlAvailableHelper.files
  and .profiles.intlSupportedShape.files >= 3 and .profiles.intlSupportedShape.variants == 2 * .profiles.intlSupportedShape.files
  and .profiles.intlSupportedSpecific.files >= 2 and .profiles.intlSupportedSpecific.variants == 2 * .profiles.intlSupportedSpecific.files
  and .profiles.intlDigitOptions.files >= 6 and .profiles.intlDigitOptions.variants == 2 * .profiles.intlDigitOptions.files
  and .profiles.intlDigitReads.files >= 3 and .profiles.intlDigitReads.variants == 2 * .profiles.intlDigitReads.files
  and .profiles.intlDigitCoercion.files >= 2 and .profiles.intlDigitCoercion.variants == 2 * .profiles.intlDigitCoercion.files
  and .profiles.intlDecimalRound.files >= 30 and .profiles.intlDecimalRound.variants == 2 * .profiles.intlDecimalRound.files
  and .profiles.intlListRender.files >= 16 and .profiles.intlListRender.variants == 2 * .profiles.intlListRender.files
  and .profiles.intlLocaleInfo.files >= 9 and .profiles.intlLocaleInfo.variants == 2 * .profiles.intlLocaleInfo.files
  and .profiles.intlLocaleInfoCompare.files >= 1 and .profiles.intlLocaleInfoCompare.variants == 2 * .profiles.intlLocaleInfoCompare.files
  and .profiles.intlLocaleInfoData.files >= 2 and .profiles.intlLocaleInfoData.variants == 2 * .profiles.intlLocaleInfoData.files
  and .profiles.intlFirstDay.files >= 2 and .profiles.intlFirstDay.variants == 2 * .profiles.intlFirstDay.files
  and .profiles.intlProbeRecord.files >= 2 and .profiles.intlProbeRecord.variants == 2 * .profiles.intlProbeRecord.files
  and .profiles.intlProbeRecordData.files >= 2 and .profiles.intlProbeRecordData.variants == 2 * .profiles.intlProbeRecordData.files
  and .profiles.intlRegion.files >= 11 and .profiles.intlRegion.variants == 2 * .profiles.intlRegion.files
  and .profiles.intlNumeral.files >= 6 and .profiles.intlNumeral.variants == 2 * .profiles.intlNumeral.files
  and .profiles.intlCatalogEntry.files >= 3 and .profiles.intlCatalogEntry.variants == 2 * .profiles.intlCatalogEntry.files
  and .profiles.intlCatalogEntryHelper.files >= 6 and .profiles.intlCatalogEntryHelper.variants == 2 * .profiles.intlCatalogEntryHelper.files
  and .profiles.intlCatalogShape.files >= 4 and .profiles.intlCatalogShape.variants == 2 * .profiles.intlCatalogShape.files
  and .profiles.intlCatalogShapeHelper.files >= 2 and .profiles.intlCatalogShapeHelper.variants == 2 * .profiles.intlCatalogShapeHelper.files
  and .profiles.intlCatalogKeys.files >= 1 and .profiles.intlCatalogKeys.variants == 2 * .profiles.intlCatalogKeys.files
  and .profiles.intlCatalogKeysCompare.files >= 1 and .profiles.intlCatalogKeysCompare.variants == 2 * .profiles.intlCatalogKeysCompare.files
  and .profiles.intlCatalogDisplayHelper.files >= 1 and .profiles.intlCatalogDisplayHelper.variants == 2 * .profiles.intlCatalogDisplayHelper.files
  and .profiles.intlSnapshot.files >= 3 and .profiles.intlSnapshot.variants == 2 * .profiles.intlSnapshot.files
  and .profiles.intlSnapshotProperty.files >= 3 and .profiles.intlSnapshotProperty.variants == 2 * .profiles.intlSnapshotProperty.files
  and .profiles.intlEmptyOptions.files >= 6 and .profiles.intlEmptyOptions.variants == 2 * .profiles.intlEmptyOptions.files
  and .profiles.intlEmptyOptionsPlural.files >= 1 and .profiles.intlEmptyOptionsPlural.variants == 2 * .profiles.intlEmptyOptionsPlural.files
  and .profiles.intlEmptyOptionsYear.files >= 1 and .profiles.intlEmptyOptionsYear.variants == 2 * .profiles.intlEmptyOptionsYear.files
  and .profiles.intlOptionBox.files >= 4 and .profiles.intlOptionBox.variants == 2 * .profiles.intlOptionBox.files
  and .profiles.intlSubclass.files >= 3 and .profiles.intlSubclass.variants == 2 * .profiles.intlSubclass.files
  and .profiles.intlSubclassCompare.files >= 1 and .profiles.intlSubclassCompare.variants == 2 * .profiles.intlSubclassCompare.files
  and .profiles.intlSubclassMethod.files >= 4 and .profiles.intlSubclassMethod.variants == 2 * .profiles.intlSubclassMethod.files
  and .profiles.intlConstructorLocales.files >= 4 and .profiles.intlConstructorLocales.variants == 2 * .profiles.intlConstructorLocales.files
  and .profiles.intlKeyword.files >= 8 and .profiles.intlKeyword.variants == 2 * .profiles.intlKeyword.files
  and .profiles.intlUnicodeKeys.files >= 1 and .profiles.intlUnicodeKeys.variants == 2 * .profiles.intlUnicodeKeys.files
  and .profiles.intlPreference.files >= 1 and .profiles.intlPreference.variants == 2 * .profiles.intlPreference.files
  and .profiles.intlPreferenceFeature.files >= 3 and .profiles.intlPreferenceFeature.variants == 2 * .profiles.intlPreferenceFeature.files
  and .profiles.intlLanguageId.files >= 6 and .profiles.intlLanguageId.variants == 2 * .profiles.intlLanguageId.files
  and .profiles.intlTagOrder.files >= 5 and .profiles.intlTagOrder.variants == 2 * .profiles.intlTagOrder.files
  and .profiles.intlTagAlias.files >= 4 and .profiles.intlTagAlias.variants == 2 * .profiles.intlTagAlias.files
  and .profiles.intlTagAliasRegion.files >= 2 and .profiles.intlTagAliasRegion.variants == 2 * .profiles.intlTagAliasRegion.files
  and .profiles.intlTagAliasZone.files >= 1 and .profiles.intlTagAliasZone.variants == 2 * .profiles.intlTagAliasZone.files
  and .profiles.intlTagBase.files >= 5 and .profiles.intlTagBase.variants == 2 * .profiles.intlTagBase.files
  and .profiles.intlTransform.files >= 1 and .profiles.intlTransform.variants == 2 * .profiles.intlTransform.files
  and .profiles.intlTransformRFC.files >= 2 and .profiles.intlTransformRFC.variants == 2 * .profiles.intlTransformRFC.files
  and .profiles.intlLocaleSlot.files >= 4 and .profiles.intlLocaleSlot.variants == 2 * .profiles.intlLocaleSlot.files
  and .profiles.intlLocaleSlotArray.files >= 1 and .profiles.intlLocaleSlotArray.variants == 2 * .profiles.intlLocaleSlotArray.files
  and .profiles.intlLocaleOriginal.files >= 5 and .profiles.intlLocaleOriginal.variants == 2 * .profiles.intlLocaleOriginal.files
  and .profiles.intlSign.files >= 21 and .profiles.intlSign.variants == 2 * .profiles.intlSign.files
  and .profiles.intlSignParts.files >= 20 and .profiles.intlSignParts.variants == 2 * .profiles.intlSignParts.files
  and .profiles.intlExponent.files >= 10 and .profiles.intlExponent.variants == 2 * .profiles.intlExponent.files
  and .profiles.intlCompact.files >= 10 and .profiles.intlCompact.variants == 2 * .profiles.intlCompact.files
  and .profiles.intlGrouping.files >= 6 and .profiles.intlGrouping.variants == 2 * .profiles.intlGrouping.files
  and .profiles.intlGroupingOptions.files >= 2 and .profiles.intlGroupingOptions.variants == 2 * .profiles.intlGroupingOptions.files
  and .profiles.intlOptionsProjected.files >= 9 and .profiles.intlOptionsProjected.variants == 2 * .profiles.intlOptionsProjected.files
  and .profiles.intlOptionsProjectedProperty.files >= 1 and .profiles.intlOptionsProjectedProperty.variants == 2 * .profiles.intlOptionsProjectedProperty.files
  and .profiles.intlBoundFields.files >= 7 and .profiles.intlBoundFields.variants == 2 * .profiles.intlBoundFields.files
  and .profiles.intlBoundFieldsProperty.files >= 6 and .profiles.intlBoundFieldsProperty.variants == 2 * .profiles.intlBoundFieldsProperty.files
  and .profiles.intlBoundFieldsArray.files >= 3 and .profiles.intlBoundFieldsArray.variants == 2 * .profiles.intlBoundFieldsArray.files
  and .profiles.intlTestString.files >= 10 and .profiles.intlTestString.variants == 2 * .profiles.intlTestString.files
  and .profiles.intlTestOptions.files >= 4 and .profiles.intlTestOptions.variants == 2 * .profiles.intlTestOptions.files
  and .profiles.intlLocaleShapes.files >= 5 and .profiles.intlLocaleShapes.variants == 2 * .profiles.intlLocaleShapes.files
  and .profiles.intlLocaleTraps.files >= 2 and .profiles.intlLocaleTraps.variants == 2 * .profiles.intlLocaleTraps.files
  and .profiles.intlIgnored.files >= 3 and .profiles.intlIgnored.variants == 2 * .profiles.intlIgnored.files
  and .profiles.intlPrototypeTaint.files >= 9 and .profiles.intlPrototypeTaint.variants == 2 * .profiles.intlPrototypeTaint.files
  and .profiles.intlDisplayCode.files >= 6 and .profiles.intlDisplayCode.variants == 2 * .profiles.intlDisplayCode.files
  and .profiles.intlDisplayVariants.files >= 1 and .profiles.intlDisplayVariants.variants == 2 * .profiles.intlDisplayVariants.files
  and .profiles.intlDisplayExtra.files >= 1 and .profiles.intlDisplayExtra.variants == 2 * .profiles.intlDisplayExtra.files
  and .profiles.intlNumberUnit.files >= 4 and .profiles.intlNumberUnit.variants == 2 * .profiles.intlNumberUnit.files
  and .profiles.intlSanctioned.files >= 1 and .profiles.intlSanctioned.variants == 2 * .profiles.intlSanctioned.files
  and .profiles.intlSanctionedFormat.files >= 1 and .profiles.intlSanctionedFormat.variants == 2 * .profiles.intlSanctionedFormat.files
  and .profiles.intlCurrencyBase.files >= 2 and .profiles.intlCurrencyBase.variants == 2 * .profiles.intlCurrencyBase.files
  and .profiles.intlNumericAbrupt.files >= 3 and .profiles.intlNumericAbrupt.variants == 2 * .profiles.intlNumericAbrupt.files
  and .profiles.intlDateReceiver.files >= 2 and .profiles.intlDateReceiver.variants == 2 * .profiles.intlDateReceiver.files
  and .profiles.intlDateMirror.files >= 1 and .profiles.intlDateMirror.variants == 2 * .profiles.intlDateMirror.files
  and .profiles.intlDateOffset.files >= 1 and .profiles.intlDateOffset.variants == 2 * .profiles.intlDateOffset.files
  and .profiles.intlDateConflict.files >= 2 and .profiles.intlDateConflict.variants == 2 * .profiles.intlDateConflict.files
  and .profiles.intlDateZone.files >= 2 and .profiles.intlDateZone.variants == 2 * .profiles.intlDateZone.files
  and .profiles.intlDateStyle.files >= 2 and .profiles.intlDateStyle.variants == 2 * .profiles.intlDateStyle.files
  and .profiles.intlDateStylePattern.files >= 3 and .profiles.intlDateStylePattern.variants == 2 * .profiles.intlDateStylePattern.files
  and .profiles.intlArrayInvoke.files >= 1 and .profiles.intlArrayInvoke.variants == 2 * .profiles.intlArrayInvoke.files
  and .profiles.intlArrayNumber.files >= 1 and .profiles.intlArrayNumber.variants == 2 * .profiles.intlArrayNumber.files
  and .profiles.intlArrayNumberTyped.files >= 1 and .profiles.intlArrayNumberTyped.variants == 2 * .profiles.intlArrayNumberTyped.files
  and .profiles.intlDurationReject.files >= 4 and .profiles.intlDurationReject.variants == 2 * .profiles.intlDurationReject.files
  and .profiles.intlDurationTime.files >= 1 and .profiles.intlDurationTime.variants == 2 * .profiles.intlDurationTime.files
  and .profiles.intlDurationStyles.files >= 3 and .profiles.intlDurationStyles.variants == 2 * .profiles.intlDurationStyles.files
  and .profiles.intlDurationStylesKeys.files >= 1 and .profiles.intlDurationStylesKeys.variants == 2 * .profiles.intlDurationStylesKeys.files
  and .profiles.intlDurationOpts.files >= 1 and .profiles.intlDurationOpts.variants == 2 * .profiles.intlDurationOpts.files
  and .profiles.intlDurationPattern.files >= 15 and .profiles.intlDurationPattern.variants == 2 * .profiles.intlDurationPattern.files
  and .profiles.intlDurationPatternParts.files >= 15 and .profiles.intlDurationPatternParts.variants == 2 * .profiles.intlDurationPatternParts.files
  and .profiles.intlDurationClock.files >= 3 and .profiles.intlDurationClock.variants == 2 * .profiles.intlDurationClock.files
  and .profiles.intlDurationZero.files >= 1 and .profiles.intlDurationZero.variants == 2 * .profiles.intlDurationZero.files
  and .profiles.intlDurationDigital.files >= 4 and .profiles.intlDurationDigital.variants == 2 * .profiles.intlDurationDigital.files
  and .profiles.intlDurationTemporal.files >= 3 and .profiles.intlDurationTemporal.variants == 2 * .profiles.intlDurationTemporal.files
  and .profiles.intlDurationTemporalParts.files >= 3 and .profiles.intlDurationTemporalParts.variants == 2 * .profiles.intlDurationTemporalParts.files
  and .profiles.intlDurationComponents.files >= 4 and .profiles.intlDurationComponents.variants == 2 * .profiles.intlDurationComponents.files
  and .profiles.intlDateKind.files >= 4 and .profiles.intlDateKind.variants == 2 * .profiles.intlDateKind.files
  and .profiles.intlDateZoned.files >= 4 and .profiles.intlDateZoned.variants == 2 * .profiles.intlDateZoned.files
  and .profiles.intlDatePlainParts.files >= 10 and .profiles.intlDatePlainParts.variants == 2 * .profiles.intlDatePlainParts.files
  and .profiles.intlDatePlainText.files >= 10 and .profiles.intlDatePlainText.variants == 2 * .profiles.intlDatePlainText.files
  and .profiles.intlDateEdge.files >= 4 and .profiles.intlDateEdge.variants == 2 * .profiles.intlDateEdge.files
  and .profiles.intlDateString.files >= 4 and .profiles.intlDateString.variants == 2 * .profiles.intlDateString.files
  and .profiles.intlDateFraction.files >= 4 and .profiles.intlDateFraction.variants == 2 * .profiles.intlDateFraction.files
  and .profiles.intlDateCollapse.files >= 2 and .profiles.intlDateCollapse.variants == 2 * .profiles.intlDateCollapse.files
  and .profiles.intlDateUpdate.files >= 2 and .profiles.intlDateUpdate.variants == 2 * .profiles.intlDateUpdate.files
  and .profiles.intlDateCalendar.files >= 3 and .profiles.intlDateCalendar.variants == 2 * .profiles.intlDateCalendar.files
  and .profiles.intlMathRange.files >= 3 and .profiles.intlMathRange.variants == 2 * .profiles.intlMathRange.files
  and .profiles.intlMathSingle.files >= 3 and .profiles.intlMathSingle.variants == 2 * .profiles.intlMathSingle.files
  and .profiles.intlMathSingleNaN.files >= 1 and .profiles.intlMathSingleNaN.variants == 2 * .profiles.intlMathSingleNaN.files
  and .profiles.intlIntrinsic.files >= 4 and .profiles.intlIntrinsic.variants == 2 * .profiles.intlIntrinsic.files
  and .profiles.intlIntrinsicPrototype.files >= 4 and .profiles.intlIntrinsicPrototype.variants == 2 * .profiles.intlIntrinsicPrototype.files
  and .profiles.intlUnbox.files >= 3 and .profiles.intlUnbox.variants == 2 * .profiles.intlUnbox.files
  and .profiles.intlCompare.files >= 3 and .profiles.intlCompare.variants == 2 * .profiles.intlCompare.files
  and .profiles.intlSegmentWalk.files >= 3 and .profiles.intlSegmentWalk.variants == 2 * .profiles.intlSegmentWalk.files
  and .profiles.intlSegmentFields.files >= 5 and .profiles.intlSegmentFields.variants == 2 * .profiles.intlSegmentFields.files
  and .profiles.intlSegmentEdge.files >= 2 and .profiles.intlSegmentEdge.variants == 2 * .profiles.intlSegmentEdge.files
  and .profiles.intlSegmentOffset.files >= 1 and .profiles.intlSegmentOffset.variants == 2 * .profiles.intlSegmentOffset.files
  and .profiles.intlSegmentOffsetOne.files >= 1 and .profiles.intlSegmentOffsetOne.variants == 2 * .profiles.intlSegmentOffsetOne.files
  and .profiles.intlSegmentOptions.files >= 1 and .profiles.intlSegmentOptions.variants == 2 * .profiles.intlSegmentOptions.files
  and .profiles.intlSegmentString.files >= 1 and .profiles.intlSegmentString.variants == 2 * .profiles.intlSegmentString.files
  and .profiles.intlPluralSpecial.files >= 1 and .profiles.intlPluralSpecial.variants == 2 * .profiles.intlPluralSpecial.files
  and .profiles.intlPluralText.files >= 2 and .profiles.intlPluralText.variants == 2 * .profiles.intlPluralText.files
  and .profiles.intlPluralMembers.files >= 4 and .profiles.intlPluralMembers.variants == 2 * .profiles.intlPluralMembers.files
  and .profiles.intlPluralOrder.files >= 2 and .profiles.intlPluralOrder.variants == 2 * .profiles.intlPluralOrder.files
  and .profiles.intlPluralNotation.files >= 2 and .profiles.intlPluralNotation.variants == 2 * .profiles.intlPluralNotation.files
  and .profiles.intlPluralTaint.files >= 1 and .profiles.intlPluralTaint.variants == 2 * .profiles.intlPluralTaint.files
  and .profiles.intlPluralProperties.files >= 1 and .profiles.intlPluralProperties.variants == 2 * .profiles.intlPluralProperties.files
  and .profiles.intlPluralData.files >= 1 and .profiles.intlPluralData.variants == 2 * .profiles.intlPluralData.files
  and .profiles.intlPluralDataRange.files >= 1 and .profiles.intlPluralDataRange.variants == 2 * .profiles.intlPluralDataRange.files
  and .profiles.intlPluralFrench.files >= 1 and .profiles.intlPluralFrench.variants == 2 * .profiles.intlPluralFrench.files
  and .profiles.intlLocaleConvert.files >= 1 and .profiles.intlLocaleConvert.variants == 2 * .profiles.intlLocaleConvert.files
  and .profiles.intlLocaleDirection.files >= 2 and .profiles.intlLocaleDirection.variants == 2 * .profiles.intlLocaleDirection.files
  and .profiles.intlLocaleLookup.files >= 5 and .profiles.intlLocaleLookup.variants == 2 * .profiles.intlLocaleLookup.files
  and .profiles.intlLocaleLookupOrder.files >= 1 and .profiles.intlLocaleLookupOrder.variants == 2 * .profiles.intlLocaleLookupOrder.files
  and .profiles.intlLocaleLikely.files >= 3 and .profiles.intlLocaleLikely.variants == 2 * .profiles.intlLocaleLikely.files
  and .profiles.intlLocaleLegacy.files >= 1 and .profiles.intlLocaleLegacy.variants == 2 * .profiles.intlLocaleLegacy.files
  and .profiles.intlCollatorKeys.files >= 2 and .profiles.intlCollatorKeys.variants == 2 * .profiles.intlCollatorKeys.files
  and .profiles.intlCollatorKeysCo.files >= 1 and .profiles.intlCollatorKeysCo.variants == 2 * .profiles.intlCollatorKeysCo.files
  and .profiles.intlCollatorKeysTag.files >= 2 and .profiles.intlCollatorKeysTag.variants == 2 * .profiles.intlCollatorKeysTag.files
  and .profiles.intlCollatorKeysUsage.files >= 1 and .profiles.intlCollatorKeysUsage.variants == 2 * .profiles.intlCollatorKeysUsage.files
  and .profiles.intlLegacyMatch.files >= 3 and .profiles.intlLegacyMatch.variants == 2 * .profiles.intlLegacyMatch.files
  and .profiles.intlCollatorSort.files >= 1 and .profiles.intlCollatorSort.variants == 2 * .profiles.intlCollatorSort.files
  and .profiles.intlCollatorSortLocale.files >= 1 and .profiles.intlCollatorSortLocale.variants == 2 * .profiles.intlCollatorSortLocale.files
  and .profiles.intlCollatorEqual.files >= 1 and .profiles.intlCollatorEqual.variants == 2 * .profiles.intlCollatorEqual.files
  and .profiles.intlCollatorPunct.files >= 1 and .profiles.intlCollatorPunct.variants == 2 * .profiles.intlCollatorPunct.files
  and .profiles.intlCollatorPunctDefaults.files >= 1 and .profiles.intlCollatorPunctDefaults.variants == 2 * .profiles.intlCollatorPunctDefaults.files
  and .profiles.intlCollatorPunctScale.files >= 1 and .profiles.intlCollatorPunctScale.variants == 2 * .profiles.intlCollatorPunctScale.files
  and .profiles.intlCollatorData.files >= 1 and .profiles.intlCollatorData.variants == 2 * .profiles.intlCollatorData.files
  and .profiles.intlCollatorDataPhone.files >= 1 and .profiles.intlCollatorDataPhone.variants == 2 * .profiles.intlCollatorDataPhone.files
  and .profiles.intlCollatorDataUsage.files >= 1 and .profiles.intlCollatorDataUsage.variants == 2 * .profiles.intlCollatorDataUsage.files
  and .profiles.intlCollatorFilter.files >= 1 and .profiles.intlCollatorFilter.variants == 2 * .profiles.intlCollatorFilter.files
  and .profiles.intlCollatorRequested.files >= 1 and .profiles.intlCollatorRequested.variants == 2 * .profiles.intlCollatorRequested.files
  and .profiles.intlCollatorRequestedOptions.files >= 1 and .profiles.intlCollatorRequestedOptions.variants == 2 * .profiles.intlCollatorRequestedOptions.files
  and .profiles.intlCollatorIgnored.files >= 1 and .profiles.intlCollatorIgnored.variants == 2 * .profiles.intlCollatorIgnored.files
  and .profiles.intlCollatorResolved.files >= 1 and .profiles.intlCollatorResolved.variants == 2 * .profiles.intlCollatorResolved.files
  and .profiles.intlCase.files >= 6 and .profiles.intlCase.variants == 2 * .profiles.intlCase.files
  and .profiles.intlCaseDotted.files >= 1 and .profiles.intlCaseDotted.variants == 2 * .profiles.intlCaseDotted.files
  and .profiles.intlFormatBig.files >= 1 and .profiles.intlFormatBig.variants == 2 * .profiles.intlFormatBig.files
  and .profiles.intlFormatMap.files >= 1 and .profiles.intlFormatMap.variants == 2 * .profiles.intlFormatMap.files
  and .profiles.intlFormatBound.files >= 1 and .profiles.intlFormatBound.variants == 2 * .profiles.intlFormatBound.files
  and .profiles.intlBigDecimal.files >= 2 and .profiles.intlBigDecimal.variants == 2 * .profiles.intlBigDecimal.files
  and .profiles.intlStyleDigits.files >= 2 and .profiles.intlStyleDigits.variants == 2 * .profiles.intlStyleDigits.files
  and .profiles.intlModeAbrupt.files >= 1 and .profiles.intlModeAbrupt.variants == 2 * .profiles.intlModeAbrupt.files
  and .profiles.intlSystemChoice.files >= 1 and .profiles.intlSystemChoice.variants == 2 * .profiles.intlSystemChoice.files
  and .profiles.intlSystemChoiceIncludes.files >= 1 and .profiles.intlSystemChoiceIncludes.variants == 2 * .profiles.intlSystemChoiceIncludes.files
  and .profiles.intlSystemDigits.files >= 1 and .profiles.intlSystemDigits.variants == 2 * .profiles.intlSystemDigits.files
  and .profiles.intlRoundInput.files >= 3 and .profiles.intlRoundInput.variants == 2 * .profiles.intlRoundInput.files
  and .profiles.intlRoundMatrix.files >= 1 and .profiles.intlRoundMatrix.variants == 2 * .profiles.intlRoundMatrix.files
  and .profiles.intlPlainNumber.files >= 3 and .profiles.intlPlainNumber.variants == 2 * .profiles.intlPlainNumber.files
  and .profiles.intlPlainSpecial.files >= 2 and .profiles.intlPlainSpecial.variants == 2 * .profiles.intlPlainSpecial.files
  and .profiles.intlSpeed.files >= 3 and .profiles.intlSpeed.variants == 2 * .profiles.intlSpeed.files
  and .profiles.intlSpeedParts.files >= 3 and .profiles.intlSpeedParts.variants == 2 * .profiles.intlSpeedParts.files
  and .profiles.intlSpeedMeter.files >= 1 and .profiles.intlSpeedMeter.variants == 2 * .profiles.intlSpeedMeter.files
  and .profiles.intlSpeedSpacing.files >= 2 and .profiles.intlSpeedSpacing.variants == 2 * .profiles.intlSpeedSpacing.files
  and .profiles.intlSpeedSpacingParts.files >= 2 and .profiles.intlSpeedSpacingParts.variants == 2 * .profiles.intlSpeedSpacingParts.files
  and .profiles.intlInertKeys.files >= 1 and .profiles.intlInertKeys.variants == 2 * .profiles.intlInertKeys.files
  and .profiles.intlInertKeysDate.files >= 1 and .profiles.intlInertKeysDate.variants == 2 * .profiles.intlInertKeysDate.files
  and .profiles.intlPrecisionParts.files >= 1 and .profiles.intlPrecisionParts.variants == 2 * .profiles.intlPrecisionParts.files
  and .profiles.intlPrecisionPartsDeep.files >= 1 and .profiles.intlPrecisionPartsDeep.variants == 2 * .profiles.intlPrecisionPartsDeep.files
  and .profiles.intlNumberSpan.files >= 2 and .profiles.intlNumberSpan.variants == 2 * .profiles.intlNumberSpan.files
  and .profiles.intlNumberSpanParts.files >= 1 and .profiles.intlNumberSpanParts.variants == 2 * .profiles.intlNumberSpanParts.files
  and .profiles.intlNumberRebuild.files >= 1 and .profiles.intlNumberRebuild.variants == 2 * .profiles.intlNumberRebuild.files
  and .profiles.intlNumberResolved.files >= 1 and .profiles.intlNumberResolved.variants == 2 * .profiles.intlNumberResolved.files
  and .profiles.intlRelativeResult.files >= 1 and .profiles.intlRelativeResult.variants == 2 * .profiles.intlRelativeResult.files
  and .profiles.intlDayPeriod.files >= 6 and .profiles.intlDayPeriod.variants == 2 * .profiles.intlDayPeriod.files
  and .profiles.intlSubsecond.files >= 2 and .profiles.intlSubsecond.variants == 2 * .profiles.intlSubsecond.files
  and .profiles.intlSubsecondRange.files >= 2 and .profiles.intlSubsecondRange.variants == 2 * .profiles.intlSubsecondRange.files
  and .profiles.intlTemporalEra.files >= 2 and .profiles.intlTemporalEra.variants == 2 * .profiles.intlTemporalEra.files
  and .profiles.intlTemporalOverlap.files >= 4 and .profiles.intlTemporalOverlap.variants == 2 * .profiles.intlTemporalOverlap.files
  and .profiles.intlTemporalStyle.files >= 5 and .profiles.intlTemporalStyle.variants == 2 * .profiles.intlTemporalStyle.files
  and .profiles.intlTemporalZone.files >= 2 and .profiles.intlTemporalZone.variants == 2 * .profiles.intlTemporalZone.files
  and .profiles.intlTemporalZoneParts.files >= 2 and .profiles.intlTemporalZoneParts.variants == 2 * .profiles.intlTemporalZoneParts.files
  and .profiles.intlTemporalLongDay.files >= 1 and .profiles.intlTemporalLongDay.variants == 2 * .profiles.intlTemporalLongDay.files
  and .profiles.intlNamedZone.files >= 2 and .profiles.intlNamedZone.variants == 2 * .profiles.intlNamedZone.files
  and .profiles.intlCalendarChoice.files >= 2 and .profiles.intlCalendarChoice.variants == 2 * .profiles.intlCalendarChoice.files
  and .profiles.intlCalendarFuture.files >= 1 and .profiles.intlCalendarFuture.variants == 2 * .profiles.intlCalendarFuture.files
  and .profiles.intlCalendarOverride.files >= 1 and .profiles.intlCalendarOverride.variants == 2 * .profiles.intlCalendarOverride.files
  and .profiles.intlDateSystems.files >= 1 and .profiles.intlDateSystems.variants == 2 * .profiles.intlDateSystems.files
  and .profiles.intlDateSystemsCasing.files >= 1 and .profiles.intlDateSystemsCasing.variants == 2 * .profiles.intlDateSystemsCasing.files
  and .profiles.intlHourCycle.files >= 1 and .profiles.intlHourCycle.variants == 2 * .profiles.intlHourCycle.files
  and .profiles.intlHourTime.files >= 1 and .profiles.intlHourTime.variants == 2 * .profiles.intlHourTime.files
  and .profiles.intlHourDate.files >= 1 and .profiles.intlHourDate.variants == 2 * .profiles.intlHourDate.files
  and .profiles.intlHourLocale.files >= 1 and .profiles.intlHourLocale.variants == 2 * .profiles.intlHourLocale.files
  and .profiles.intlHourHelper.files >= 1 and .profiles.intlHourHelper.variants == 2 * .profiles.intlHourHelper.files
  and .profiles.intlDateGetters.files >= 1 and .profiles.intlDateGetters.variants == 2 * .profiles.intlDateGetters.files
  and .profiles.intlDateCapture.files >= 2 and .profiles.intlDateCapture.variants == 2 * .profiles.intlDateCapture.files
  and .profiles.intlDateTaint.files >= 1 and .profiles.intlDateTaint.variants == 2 * .profiles.intlDateTaint.files
  and .profiles.intlZoneClock.files >= 2 and .profiles.intlZoneClock.variants == 2 * .profiles.intlZoneClock.files
  and .profiles.intlClockDigits.files >= 1 and .profiles.intlClockDigits.variants == 2 * .profiles.intlClockDigits.files
  and .profiles.intlLunarFields.files >= 3 and .profiles.intlLunarFields.variants == 2 * .profiles.intlLunarFields.files
  and .profiles.intlLunarFieldsTemporal.files >= 1 and .profiles.intlLunarFieldsTemporal.variants == 2 * .profiles.intlLunarFieldsTemporal.files
  and .profiles.intlLunarCycle.files >= 1 and .profiles.intlLunarCycle.variants == 2 * .profiles.intlLunarCycle.files
  and .profiles.intlLunarCycleParts.files >= 1 and .profiles.intlLunarCycleParts.variants == 2 * .profiles.intlLunarCycleParts.files
  and .profiles.intlLunarCycleCount.files >= 1 and .profiles.intlLunarCycleCount.variants == 2 * .profiles.intlLunarCycleCount.files
  and .profiles.intlLunarMonth.files >= 1 and .profiles.intlLunarMonth.variants == 2 * .profiles.intlLunarMonth.files
  and .profiles.intlLunarCompare.files >= 1 and .profiles.intlLunarCompare.variants == 2 * .profiles.intlLunarCompare.files
  and .profiles.intlGetter.files >= 31 and .profiles.intlGetter.variants == 2 * .profiles.intlGetter.files
  and .profiles.arrayInherited.files >= 14 and .profiles.arrayInherited.variants == 2 * .profiles.arrayInherited.files
  and .profiles.regExpOutput.files >= 2 and .profiles.regExpOutput.variants == 2 * .profiles.regExpOutput.files
  and .profiles.ordinaryParameterSloppy.files >= 12 and .profiles.ordinaryParameterSloppy.variants == .profiles.ordinaryParameterSloppy.files
  and .profiles.regExpPatternReplace.files >= 1 and .profiles.regExpPatternReplace.variants == 2 * .profiles.regExpPatternReplace.files
  and .profiles.arrayZero.files >= 11 and .profiles.arrayZero.variants == 2 * .profiles.arrayZero.files
  and .profiles.regExpSequence.files >= 1 and .profiles.regExpSequence.variants == 2 * .profiles.regExpSequence.files
  and .profiles.ordinaryComparator.files >= 1 and .profiles.ordinaryComparator.variants == 2 * .profiles.ordinaryComparator.files
  and .profiles.arraySparse.files >= 9 and .profiles.arraySparse.variants == 2 * .profiles.arraySparse.files
  and .profiles.intlBrand.files >= 31 and .profiles.intlBrand.variants == 2 * .profiles.intlBrand.files
  and .profiles.ordinarySine.files >= 1 and .profiles.ordinarySine.variants == 2 * .profiles.ordinarySine.files
  and .profiles.arrayOrder.files >= 8 and .profiles.arrayOrder.variants == 2 * .profiles.arrayOrder.files
  and .profiles.regExpPassage.files >= 3 and .profiles.regExpPassage.variants == 2 * .profiles.regExpPassage.files
  and .profiles.arrayBarrierSloppy.files >= 9 and .profiles.arrayBarrierSloppy.variants == .profiles.arrayBarrierSloppy.files
  and .profiles.evalResult.files >= 25 and .profiles.evalResult.variants == 2 * .profiles.evalResult.files
  and .profiles.regExpDetached.files >= 1 and .profiles.regExpDetached.variants == 2 * .profiles.regExpDetached.files
  and .profiles.evalSyntax.files >= 11 and .profiles.evalSyntax.variants == 2 * .profiles.evalSyntax.files
  and .profiles.arrayDelete.files >= 14 and .profiles.arrayDelete.variants == 2 * .profiles.arrayDelete.files
  and .profiles.intlBuiltin.files >= 4 and .profiles.intlBuiltin.variants == 2 * .profiles.intlBuiltin.files
  and .profiles.intlParent.files >= 4 and .profiles.intlParent.variants == 2 * .profiles.intlParent.files
  and .profiles.intlBuiltinHelper.files >= 21 and .profiles.intlBuiltinHelper.variants == 2 * .profiles.intlBuiltinHelper.files
  and .profiles.evalStrictnessSloppy.files >= 3 and .profiles.evalStrictnessSloppy.variants == .profiles.evalStrictnessSloppy.files
  and .profiles.evalStrictnessStrict.files >= 7 and .profiles.evalStrictnessStrict.variants == .profiles.evalStrictnessStrict.files
  and .profiles.evalStrictness.files >= 4 and .profiles.evalStrictness.variants == 2 * .profiles.evalStrictness.files
  and .profiles.arrayHolder.files >= 5 and .profiles.arrayHolder.variants == 2 * .profiles.arrayHolder.files
  and .profiles.regExpQuote.files >= 4 and .profiles.regExpQuote.variants == 2 * .profiles.regExpQuote.files
  and .profiles.arrayFormals.files >= 4 and .profiles.arrayFormals.variants == 2 * .profiles.arrayFormals.files
  and .profiles.regExpQuoteUnicode.files >= 1 and .profiles.regExpQuoteUnicode.variants == 2 * .profiles.regExpQuoteUnicode.files
  and .profiles.evalScopes.files >= 13 and .profiles.evalScopes.variants == 2 * .profiles.evalScopes.files
  and .profiles.evalScopesSloppy.files >= 4 and .profiles.evalScopesSloppy.variants == .profiles.evalScopesSloppy.files
  and .profiles.evalScopesStrict.files >= 1 and .profiles.evalScopesStrict.variants == .profiles.evalScopesStrict.files
  and .profiles.intlBound.files >= 6 and .profiles.intlBound.variants == 2 * .profiles.intlBound.files
  and .profiles.arrayCreated.files >= 10 and .profiles.arrayCreated.variants == 2 * .profiles.arrayCreated.files
  and .profiles.regExpFunction.files >= 2 and .profiles.regExpFunction.variants == 2 * .profiles.regExpFunction.files
  and .profiles.evalLexical.files >= 12 and .profiles.evalLexical.variants == 2 * .profiles.evalLexical.files
  and .profiles.resourceMetadata.files >= 39 and .profiles.resourceMetadata.variants == 2 * .profiles.resourceMetadata.files
  and .profiles.regExpLine.files >= 17 and .profiles.regExpLine.variants == 2 * .profiles.regExpLine.files
  and .profiles.arrayLive.files >= 7 and .profiles.arrayLive.variants == 2 * .profiles.arrayLive.files
  and .profiles.editionMetadata.files >= 25 and .profiles.editionMetadata.variants == 2 * .profiles.editionMetadata.files
  and .profiles.atomicsMetadata.files >= 3 and .profiles.atomicsMetadata.variants == 2 * .profiles.atomicsMetadata.files
  and .profiles.regExpBirth.files >= 9 and .profiles.regExpBirth.variants == 2 * .profiles.regExpBirth.files
  and .profiles.arrayBrands.files >= 4 and .profiles.arrayBrands.variants == 2 * .profiles.arrayBrands.files
  and .profiles.evalPreflightSloppy.files >= 4 and .profiles.evalPreflightSloppy.variants == .profiles.evalPreflightSloppy.files
  and .profiles.evalPreflightStrict.files >= 2 and .profiles.evalPreflightStrict.variants == .profiles.evalPreflightStrict.files
  and .profiles.evalPreflight.files >= 9 and .profiles.evalPreflight.variants == 2 * .profiles.evalPreflight.files
  and .profiles.regExpLastIndex.files >= 1 and .profiles.regExpLastIndex.variants == 2 * .profiles.regExpLastIndex.files
  and .profiles.arrayEdge.files >= 3 and .profiles.arrayEdge.variants == 2 * .profiles.arrayEdge.files
  and .profiles.arrayEdgeCompare.files >= 1 and .profiles.arrayEdgeCompare.variants == 2 * .profiles.arrayEdgeCompare.files
  and .profiles.evalGlobalSloppy.files >= 5 and .profiles.evalGlobalSloppy.variants == .profiles.evalGlobalSloppy.files
  and .profiles.evalGlobal.files >= 5 and .profiles.evalGlobal.variants == 2 * .profiles.evalGlobal.files
  and .profiles.evalGlobalMultiSloppy.files >= 1 and .profiles.evalGlobalMultiSloppy.variants == .profiles.evalGlobalMultiSloppy.files
  and .profiles.evalGlobalMulti.files >= 1 and .profiles.evalGlobalMulti.variants == 2 * .profiles.evalGlobalMulti.files
  and .profiles.regExpFactory.files >= 1 and .profiles.regExpFactory.variants == 2 * .profiles.regExpFactory.files
  and .profiles.regExpCodePoint.files >= 1 and .profiles.regExpCodePoint.variants == 2 * .profiles.regExpCodePoint.files
  and .profiles.evalCellsSloppy.files >= 6 and .profiles.evalCellsSloppy.variants == .profiles.evalCellsSloppy.files
  and .profiles.regExpCell.files >= 1 and .profiles.regExpCell.variants == 2 * .profiles.regExpCell.files
  and .profiles.arrayHost.files >= 16 and .profiles.arrayHost.variants == 2 * .profiles.arrayHost.files
  and .profiles.evalVisibilitySloppy.files >= 2 and .profiles.evalVisibilitySloppy.variants == .profiles.evalVisibilitySloppy.files
  and .profiles.evalVisibilityStrict.files >= 5 and .profiles.evalVisibilityStrict.variants == .profiles.evalVisibilityStrict.files
  and .profiles.evalVisibility.files >= 6 and .profiles.evalVisibility.variants == 2 * .profiles.evalVisibility.files
  and .profiles.regExpLink.files >= 1 and .profiles.regExpLink.variants == 2 * .profiles.regExpLink.files
  and .profiles.arrayNeedle.files >= 8 and .profiles.arrayNeedle.variants == 2 * .profiles.arrayNeedle.files
  and .profiles.regExpNameEval.files >= 1 and .profiles.regExpNameEval.variants == 2 * .profiles.regExpNameEval.files
  and .profiles.evalMeta.files >= 16 and .profiles.evalMeta.variants == 2 * .profiles.evalMeta.files
  and .profiles.arrayOffset.files >= 8 and .profiles.arrayOffset.variants == 2 * .profiles.arrayOffset.files
  and .profiles.regExpText.files >= 1 and .profiles.regExpText.variants == 2 * .profiles.regExpText.files
  and .profiles.arrayProbesSloppy.files >= 2 and .profiles.arrayProbesSloppy.variants == .profiles.arrayProbesSloppy.files
  and .profiles.resourceStack.files >= 49 and .profiles.resourceStack.variants == 2 * .profiles.resourceStack.files
  and .profiles.evalOtherRealm.files >= 1 and .profiles.evalOtherRealm.variants == 2 * .profiles.evalOtherRealm.files
  and .profiles.regExpCompileTraits.files >= 3 and .profiles.regExpCompileTraits.variants == 2 * .profiles.regExpCompileTraits.files
  and .profiles.resourceBrand.files >= 22 and .profiles.resourceBrand.variants == 2 * .profiles.resourceBrand.files
  and .profiles.arrayHas.files >= 2 and .profiles.arrayHas.variants == 2 * .profiles.arrayHas.files
  and .profiles.resourceConstruct.files >= 10 and .profiles.resourceConstruct.variants == 2 * .profiles.resourceConstruct.files
  and .profiles.resourceIsConstructor.files >= 12 and .profiles.resourceIsConstructor.variants == 2 * .profiles.resourceIsConstructor.files
  and .profiles.blockBindings.files >= 17 and .profiles.blockBindings.variants == 2 * .profiles.blockBindings.files
  and .profiles.regExpRecompile.files >= 7 and .profiles.regExpRecompile.variants == 2 * .profiles.regExpRecompile.files
  and .profiles.resourceInspect.files >= 14 and .profiles.resourceInspect.variants == 2 * .profiles.resourceInspect.files
  and .profiles.arrayIncludes.files >= 2 and .profiles.arrayIncludes.variants == 2 * .profiles.arrayIncludes.files
  and .profiles.arrayIncludesCompare.files >= 1 and .profiles.arrayIncludesCompare.variants == 2 * .profiles.arrayIncludesCompare.files
  and .profiles.blockLeave.files >= 14 and .profiles.blockLeave.variants == 2 * .profiles.blockLeave.files
  and .profiles.regExpCompileAlias.files >= 4 and .profiles.regExpCompileAlias.variants == 2 * .profiles.regExpCompileAlias.files
  and .profiles.blockMissing.files >= 1 and .profiles.blockMissing.variants == 2 * .profiles.blockMissing.files
  and .profiles.resourceTurn.files >= 7 and .profiles.resourceTurn.variants == 2 * .profiles.resourceTurn.files
  and .profiles.regExpCompileGuard.files >= 3 and .profiles.regExpCompileGuard.variants == 2 * .profiles.regExpCompileGuard.files
  and .profiles.blockRedeclare.files >= 6 and .profiles.blockRedeclare.variants == 2 * .profiles.blockRedeclare.files
  and .profiles.regExpCompileCoercion.files >= 2 and .profiles.regExpCompileCoercion.variants == 2 * .profiles.regExpCompileCoercion.files
  and .profiles.iteratorSearch.files >= 5 and .profiles.iteratorSearch.variants == 2 * .profiles.iteratorSearch.files
  and .profiles.resourceReject.files >= 2 and .profiles.resourceReject.variants == 2 * .profiles.resourceReject.files
  and .profiles.iteratorFloat.files >= 2 and .profiles.iteratorFloat.variants == 2 * .profiles.iteratorFloat.files
  and .profiles.regExpCompileProperties.files >= 1 and .profiles.regExpCompileProperties.variants == 2 * .profiles.regExpCompileProperties.files
  and .profiles.blockKeys.files >= 3 and .profiles.blockKeys.variants == 2 * .profiles.blockKeys.files
  and .profiles.arrayAt.files >= 4 and .profiles.arrayAt.variants == 2 * .profiles.arrayAt.files
  and .profiles.regExpCompileFlags.files >= 1 and .profiles.regExpCompileFlags.variants == 2 * .profiles.regExpCompileFlags.files
  and .profiles.resourceNewTarget.files >= 8 and .profiles.resourceNewTarget.variants == 2 * .profiles.resourceNewTarget.files
  and .profiles.resourceTargetRealmCase.files >= 2 and .profiles.resourceTargetRealmCase.variants == 2 * .profiles.resourceTargetRealmCase.files
  and .profiles.iteratorAt.files >= 2 and .profiles.iteratorAt.variants == 2 * .profiles.iteratorAt.files
  and .profiles.valueChoice.files >= 20 and .profiles.valueChoice.variants == 2 * .profiles.valueChoice.files
  and .profiles.regExpCompileSplit.files >= 2 and .profiles.regExpCompileSplit.variants == 2 * .profiles.regExpCompileSplit.files;

def arraysAndResources:
  .profiles.arrayCopy.files >= 9 and .profiles.arrayCopy.variants == 2 * .profiles.arrayCopy.files
  and .profiles.arrayCopyCompare.files >= 4 and .profiles.arrayCopyCompare.variants == 2 * .profiles.arrayCopyCompare.files
  and .profiles.branchValue.files >= 14 and .profiles.branchValue.variants == 2 * .profiles.branchValue.files
  and .profiles.regExpLegacyMatch.files >= 6 and .profiles.regExpLegacyMatch.variants == 2 * .profiles.regExpLegacyMatch.files
  and .profiles.branchSyntaxEval.files >= 1 and .profiles.branchSyntaxEval.variants == 2 * .profiles.branchSyntaxEval.files
  and .profiles.branchSyntax.files >= 1 and .profiles.branchSyntax.variants == 2 * .profiles.branchSyntax.files
  and .profiles.regExpLegacyParts.files >= 4 and .profiles.regExpLegacyParts.variants == 2 * .profiles.regExpLegacyParts.files
  and .profiles.arrayCopyOrder.files >= 7 and .profiles.arrayCopyOrder.variants == 2 * .profiles.arrayCopyOrder.files
  and .profiles.regExpLegacyArray.files >= 1 and .profiles.regExpLegacyArray.variants == 2 * .profiles.regExpLegacyArray.files
  and .profiles.regExpLegacyReuse.files >= 1 and .profiles.regExpLegacyReuse.variants == 2 * .profiles.regExpLegacyReuse.files
  and .profiles.arrayBorrow.files >= 5 and .profiles.arrayBorrow.variants == 2 * .profiles.arrayBorrow.files
  and .profiles.arrayBorrowCompare.files >= 1 and .profiles.arrayBorrowCompare.variants == 2 * .profiles.arrayBorrowCompare.files
  and .profiles.chainFlow.files >= 5 and .profiles.chainFlow.variants == 2 * .profiles.chainFlow.files
  and .profiles.regExpLegacyBehind.files >= 1 and .profiles.regExpLegacyBehind.variants == 2 * .profiles.regExpLegacyBehind.files
  and .profiles.arrayHook.files >= 8 and .profiles.arrayHook.variants == 2 * .profiles.arrayHook.files
  and .profiles.regExpLegacyNames.files >= 1 and .profiles.regExpLegacyNames.variants == 2 * .profiles.regExpLegacyNames.files
  and .profiles.resourceEffect.files >= 14 and .profiles.resourceEffect.variants == 2 * .profiles.resourceEffect.files
  and .profiles.resourceEffectAsync.files >= 18 and .profiles.resourceEffectAsync.variants == 2 * .profiles.resourceEffectAsync.files
  and .profiles.resourceEffectMove.files >= 1 and .profiles.resourceEffectMove.variants == 2 * .profiles.resourceEffectMove.files
  and .profiles.resourceEffectMoveAsync.files >= 1 and .profiles.resourceEffectMoveAsync.variants == 2 * .profiles.resourceEffectMoveAsync.files
  and .profiles.resourceEffectOrder.files >= 1 and .profiles.resourceEffectOrder.variants == 2 * .profiles.resourceEffectOrder.files
  and .profiles.chainKey.files >= 3 and .profiles.chainKey.variants == 2 * .profiles.chainKey.files
  and .profiles.arrayRangeAbrupt.files >= 7 and .profiles.arrayRangeAbrupt.variants == 2 * .profiles.arrayRangeAbrupt.files
  and .profiles.resourceSymbols.files >= 2 and .profiles.resourceSymbols.variants == 2 * .profiles.resourceSymbols.files
  and .profiles.resourceSymbolsRealm.files >= 3 and .profiles.resourceSymbolsRealm.variants == 2 * .profiles.resourceSymbolsRealm.files
  and .profiles.resourceSymbolsProperties.files >= 3 and .profiles.resourceSymbolsProperties.variants == 2 * .profiles.resourceSymbolsProperties.files
  and .profiles.regExpGrid.files >= 1 and .profiles.regExpGrid.variants == 2 * .profiles.regExpGrid.files
  and .profiles.regExpStatement.files >= 8 and .profiles.regExpStatement.variants == 2 * .profiles.regExpStatement.files
  and .profiles.arrayCut.files >= 4 and .profiles.arrayCut.variants == 2 * .profiles.arrayCut.files
  and .profiles.regExpStatementEval.files >= 2 and .profiles.regExpStatementEval.variants == 2 * .profiles.regExpStatementEval.files
  and .profiles.chainReceiver.files >= 2 and .profiles.chainReceiver.variants == 2 * .profiles.chainReceiver.files
  and .profiles.chainOperand.files >= 2 and .profiles.chainOperand.variants == 2 * .profiles.chainOperand.files
  and .profiles.chainEval.files >= 1 and .profiles.chainEval.variants == 2 * .profiles.chainEval.files
  and .profiles.regExpTextSearch.files >= 2 and .profiles.regExpTextSearch.variants == 2 * .profiles.regExpTextSearch.files
  and .profiles.regExpTextMatch.files >= 1 and .profiles.regExpTextMatch.variants == 2 * .profiles.regExpTextMatch.files
  and .profiles.arrayFlat.files >= 5 and .profiles.arrayFlat.variants == 2 * .profiles.arrayFlat.files
  and .profiles.arrayFlatCompare.files >= 9 and .profiles.arrayFlatCompare.variants == 2 * .profiles.arrayFlatCompare.files
  and .profiles.arrayFlatStrict.files >= 1 and .profiles.arrayFlatStrict.variants == .profiles.arrayFlatStrict.files
  and .profiles.asyncChainAwait.files >= 3 and .profiles.asyncChainAwait.variants == 2 * .profiles.asyncChainAwait.files
  and .profiles.asyncChainReturn.files >= 1 and .profiles.asyncChainReturn.variants == 2 * .profiles.asyncChainReturn.files
  and .profiles.regExpTextReplace.files >= 1 and .profiles.regExpTextReplace.variants == 2 * .profiles.regExpTextReplace.files
  and .profiles.arrayFlatSpecies.files >= 1 and .profiles.arrayFlatSpecies.variants == 2 * .profiles.arrayFlatSpecies.files
  and .profiles.arrayFlatSpeciesCompare.files >= 3 and .profiles.arrayFlatSpeciesCompare.variants == 2 * .profiles.arrayFlatSpeciesCompare.files
  and .profiles.arrayFlatSpeciesProperties.files >= 1 and .profiles.arrayFlatSpeciesProperties.variants == 2 * .profiles.arrayFlatSpeciesProperties.files
  and .profiles.chainCall.files >= 1 and .profiles.chainCall.variants == 2 * .profiles.chainCall.files
  and .profiles.suppression.files >= 11 and .profiles.suppression.variants == 2 * .profiles.suppression.files
  and .profiles.suppressionProperties.files >= 6 and .profiles.suppressionProperties.variants == 2 * .profiles.suppressionProperties.files
  and .profiles.suppressionConstructor.files >= 1 and .profiles.suppressionConstructor.variants == 2 * .profiles.suppressionConstructor.files
  and .profiles.suppressionRealmCase.files >= 1 and .profiles.suppressionRealmCase.variants == 2 * .profiles.suppressionRealmCase.files
  and .profiles.arrayFlatProxy.files >= 2 and .profiles.arrayFlatProxy.variants == 2 * .profiles.arrayFlatProxy.files
  and .profiles.chainMember.files >= 1 and .profiles.chainMember.variants == 2 * .profiles.chainMember.files
  and .profiles.arrayFlatLike.files >= 1 and .profiles.arrayFlatLike.variants == 2 * .profiles.arrayFlatLike.files
  and .profiles.arrayFlatLikeCompare.files >= 1 and .profiles.arrayFlatLikeCompare.variants == 2 * .profiles.arrayFlatLikeCompare.files
  and .profiles.regExpTextCollect.files >= 1 and .profiles.regExpTextCollect.variants == 2 * .profiles.regExpTextCollect.files
  and .profiles.arrowBindings.files >= 20 and .profiles.arrowBindings.variants == 2 * .profiles.arrowBindings.files
  and .profiles.arrowBindingsSloppy.files >= 6 and .profiles.arrowBindingsSloppy.variants == .profiles.arrowBindingsSloppy.files
  and .profiles.arrayFlatTyped.files >= 2 and .profiles.arrayFlatTyped.variants == 2 * .profiles.arrayFlatTyped.files
  and .profiles.arrowShape.files >= 6 and .profiles.arrowShape.variants == 2 * .profiles.arrowShape.files
  and .profiles.regExpInvalidControl.files >= 2 and .profiles.regExpInvalidControl.variants == 2 * .profiles.regExpInvalidControl.files
  and .profiles.arrayAlphabet.files >= 8 and .profiles.arrayAlphabet.variants == 2 * .profiles.arrayAlphabet.files
  and .profiles.arrowCapture.files >= 5 and .profiles.arrowCapture.variants == 2 * .profiles.arrowCapture.files
  and .profiles.arrowCaptureSloppy.files >= 1 and .profiles.arrowCaptureSloppy.variants == .profiles.arrowCaptureSloppy.files
  and .profiles.regExpNewMatcher.files >= 2 and .profiles.regExpNewMatcher.variants == 2 * .profiles.regExpNewMatcher.files
  and .profiles.arrowSuper.files >= 4 and .profiles.arrowSuper.variants == 2 * .profiles.arrowSuper.files
  and .profiles.arrayRatings.files >= 4 and .profiles.arrayRatings.variants == 2 * .profiles.arrayRatings.files
  and .profiles.regExpTextSeparator.files >= 1 and .profiles.regExpTextSeparator.variants == 2 * .profiles.regExpTextSeparator.files
  and .profiles.arrowEnvironmentSloppy.files >= 6 and .profiles.arrowEnvironmentSloppy.variants == .profiles.arrowEnvironmentSloppy.files
  and .profiles.arrowEnvironment.files >= 1 and .profiles.arrowEnvironment.variants == 2 * .profiles.arrowEnvironment.files
  and .profiles.arrowEnvironmentStrict.files >= 1 and .profiles.arrowEnvironmentStrict.variants == .profiles.arrowEnvironmentStrict.files
  and .profiles.arraySortInvalid.files >= 2 and .profiles.arraySortInvalid.variants == 2 * .profiles.arraySortInvalid.files
  and .profiles.regExpNumberSplit.files >= 2 and .profiles.regExpNumberSplit.variants == 2 * .profiles.regExpNumberSplit.files
  and .profiles.arraySortHooks.files >= 1 and .profiles.arraySortHooks.variants == 2 * .profiles.arraySortHooks.files
  and .profiles.regExpSeparatorObject.files >= 1 and .profiles.regExpSeparatorObject.variants == 2 * .profiles.regExpSeparatorObject.files
  and .profiles.templateValues.files >= 17 and .profiles.templateValues.variants == 2 * .profiles.templateValues.files
  and .profiles.arrayConcatItems.files >= 1 and .profiles.arrayConcatItems.variants == 2 * .profiles.arrayConcatItems.files
  and .profiles.arrayConcatItemsCompare.files >= 3 and .profiles.arrayConcatItemsCompare.variants == 2 * .profiles.arrayConcatItemsCompare.files
  and .profiles.arrayConcatItemsSloppy.files >= 1 and .profiles.arrayConcatItemsSloppy.variants == .profiles.arrayConcatItemsSloppy.files
  and .profiles.arrayConcatProxy.files >= 4 and .profiles.arrayConcatProxy.variants == 2 * .profiles.arrayConcatProxy.files
  and .profiles.templateExpressions.files >= 24 and .profiles.templateExpressions.variants == 2 * .profiles.templateExpressions.files
  and .profiles.arrayConcatCreate.files >= 1 and .profiles.arrayConcatCreate.variants == 2 * .profiles.arrayConcatCreate.files
  and .profiles.arrayConcatCreateProperty.files >= 2 and .profiles.arrayConcatCreateProperty.variants == 2 * .profiles.arrayConcatCreateProperty.files
  and .profiles.templateSteps.files >= 2 and .profiles.templateSteps.variants == 2 * .profiles.templateSteps.files
  and .profiles.arrayConcatClass.files >= 1 and .profiles.arrayConcatClass.variants == 2 * .profiles.arrayConcatClass.files
  and .profiles.regExpSubclassReplace.files >= 1 and .profiles.regExpSubclassReplace.variants == 2 * .profiles.regExpSubclassReplace.files
  and .profiles.arrayConcatAccess.files >= 1 and .profiles.arrayConcatAccess.variants == 2 * .profiles.arrayConcatAccess.files
  and .profiles.regExpSubclassCallback.files >= 1 and .profiles.regExpSubclassCallback.variants == 2 * .profiles.regExpSubclassCallback.files
  and .profiles.templateCache.files >= 6 and .profiles.templateCache.variants == 2 * .profiles.templateCache.files
  and .profiles.templateCacheCompile.files >= 4 and .profiles.templateCacheCompile.variants == 2 * .profiles.templateCacheCompile.files
  and .profiles.arrayConcatProto.files >= 2 and .profiles.arrayConcatProto.variants == 2 * .profiles.arrayConcatProto.files
  and .profiles.arrayConcatSparse.files >= 1 and .profiles.arrayConcatSparse.variants == 2 * .profiles.arrayConcatSparse.files
  and .profiles.templateCacheLoop.files >= 1 and .profiles.templateCacheLoop.variants == 2 * .profiles.templateCacheLoop.files
  and .profiles.templateCacheEval.files >= 1 and .profiles.templateCacheEval.variants == 2 * .profiles.templateCacheEval.files
  and .profiles.templateCacheRealm.files >= 1 and .profiles.templateCacheRealm.variants == 2 * .profiles.templateCacheRealm.files
  and .profiles.iteratorResizeSlice.files >= 2 and .profiles.iteratorResizeSlice.variants == 2 * .profiles.iteratorResizeSlice.files
  and .profiles.iteratorSavedSlice.files >= 1 and .profiles.iteratorSavedSlice.variants == 2 * .profiles.iteratorSavedSlice.files
  and .profiles.templateTags.files >= 3 and .profiles.templateTags.variants == 2 * .profiles.templateTags.files
  and .profiles.templateTagsSloppy.files >= 1 and .profiles.templateTagsSloppy.variants == .profiles.templateTagsSloppy.files
  and .profiles.templateTagsStrict.files >= 1 and .profiles.templateTagsStrict.variants == .profiles.templateTagsStrict.files
  and .profiles.templateFlow.files >= 3 and .profiles.templateFlow.variants == 2 * .profiles.templateFlow.files
  and .profiles.iteratorResizeEdit.files >= 3 and .profiles.iteratorResizeEdit.variants == 2 * .profiles.iteratorResizeEdit.files
  and .profiles.templateFrozenSloppy.files >= 1 and .profiles.templateFrozenSloppy.variants == .profiles.templateFrozenSloppy.files
  and .profiles.templateFrozenStrict.files >= 1 and .profiles.templateFrozenStrict.variants == .profiles.templateFrozenStrict.files
  and .profiles.templateFrozen.files >= 1 and .profiles.templateFrozen.variants == 2 * .profiles.templateFrozen.files
  and .profiles.iteratorFillResize.files >= 1 and .profiles.iteratorFillResize.variants == 2 * .profiles.iteratorFillResize.files
  and .profiles.descriptorView.files >= 106 and .profiles.descriptorView.variants == 2 * .profiles.descriptorView.files
  and .profiles.descriptorViewHelper.files >= 4 and .profiles.descriptorViewHelper.variants == 2 * .profiles.descriptorViewHelper.files
  and .profiles.typedCallback.files >= 112 and .profiles.typedCallback.variants == 2 * .profiles.typedCallback.files;

def callbacksAndDescriptors:
  .profiles.typedCallbackGate.files >= 22 and .profiles.typedCallbackGate.variants == 2 * .profiles.typedCallbackGate.files
  and .profiles.typedCallbackExtra.files >= 22 and .profiles.typedCallbackExtra.variants == 2 * .profiles.typedCallbackExtra.files
  and .profiles.typedCallbackThisStrict.files >= 8 and .profiles.typedCallbackThisStrict.variants == .profiles.typedCallbackThisStrict.files
  and .profiles.typedCallbackThisSloppy.files >= 8 and .profiles.typedCallbackThisSloppy.variants == .profiles.typedCallbackThisSloppy.files
  and .profiles.descriptorDiagnostic.files >= 4 and .profiles.descriptorDiagnostic.variants == 2 * .profiles.descriptorDiagnostic.files
  and .profiles.descriptorSetter.files >= 3 and .profiles.descriptorSetter.variants == 2 * .profiles.descriptorSetter.files
  and .profiles.descriptorSymbol.files == 4 and .profiles.descriptorSymbol.variants == 6
  and .profiles.descriptorCapture.files >= 3 and .profiles.descriptorCapture.variants == 2 * .profiles.descriptorCapture.files
  and .profiles.descriptorCaptureHelper.files >= 2 and .profiles.descriptorCaptureHelper.variants == 2 * .profiles.descriptorCaptureHelper.files
  and .profiles.descriptorBagArguments.files >= 2 and .profiles.descriptorBagArguments.variants == 2 * .profiles.descriptorBagArguments.files
  and .profiles.descriptorBagArgumentsHelper.files >= 1 and .profiles.descriptorBagArgumentsHelper.variants == 2 * .profiles.descriptorBagArgumentsHelper.files
  and .profiles.descriptorIntrinsicSlot.files >= 4 and .profiles.descriptorIntrinsicSlot.variants == 2 * .profiles.descriptorIntrinsicSlot.files
  and .profiles.descriptorIntrinsicSlotHelper.files >= 2 and .profiles.descriptorIntrinsicSlotHelper.variants == 2 * .profiles.descriptorIntrinsicSlotHelper.files
  and .profiles.descriptorGlobalSlot.files >= 1 and .profiles.descriptorGlobalSlot.variants == 2 * .profiles.descriptorGlobalSlot.files
  and .profiles.descriptorGlobalSlotHelper.files >= 2 and .profiles.descriptorGlobalSlotHelper.variants == 2 * .profiles.descriptorGlobalSlotHelper.files
  and .profiles.prototypeImmutable.files >= 4 and .profiles.prototypeImmutable.variants == 2 * .profiles.prototypeImmutable.files
  and .profiles.enumerateOwn.files >= 3 and .profiles.enumerateOwn.variants == 2 * .profiles.enumerateOwn.files
  and .profiles.enumerateIntrinsic.files >= 2 and .profiles.enumerateIntrinsic.variants == 2 * .profiles.enumerateIntrinsic.files
  and .profiles.enumerateArguments.files >= 2 and .profiles.enumerateArguments.variants == 2 * .profiles.enumerateArguments.files
  and .profiles.enumerateOrderMap.files >= 1 and .profiles.enumerateOrderMap.variants == 2 * .profiles.enumerateOrderMap.files
  and .profiles.enumerateValuesRecord.files >= 1 and .profiles.enumerateValuesRecord.variants == 2 * .profiles.enumerateValuesRecord.files
  and .profiles.enumerateTrapMap.files >= 1 and .profiles.enumerateTrapMap.variants == 2 * .profiles.enumerateTrapMap.files
  and .profiles.enumerateTrapMissing.files >= 1 and .profiles.enumerateTrapMissing.variants == 2 * .profiles.enumerateTrapMissing.files
  and .profiles.enumerateTrapKeys.files >= 1 and .profiles.enumerateTrapKeys.variants == 2 * .profiles.enumerateTrapKeys.files
  and .profiles.proxyLineage.files >= 1 and .profiles.proxyLineage.variants == 2 * .profiles.proxyLineage.files
  and .profiles.typedFreeze.files >= 1 and .profiles.typedFreeze.variants == 2 * .profiles.typedFreeze.files
  and .profiles.typedDefineResize.files >= 2 and .profiles.typedDefineResize.variants == 2 * .profiles.typedDefineResize.files
  and .profiles.typedDefineSeries.files >= 2 and .profiles.typedDefineSeries.variants == 2 * .profiles.typedDefineSeries.files
  and .profiles.propertyNaN.files >= 2 and .profiles.propertyNaN.variants == 2 * .profiles.propertyNaN.files
  and .profiles.errorIntegrity.files >= 1 and .profiles.errorIntegrity.variants == 2 * .profiles.errorIntegrity.files
  and .profiles.enumerateOwnFlag.files >= 2 and .profiles.enumerateOwnFlag.variants == 2 * .profiles.enumerateOwnFlag.files
  and .profiles.prototypeInstance.files >= 3 and .profiles.prototypeInstance.variants == 2 * .profiles.prototypeInstance.files
  and .profiles.descriptorRepeat.files >= 2 and .profiles.descriptorRepeat.variants == 2 * .profiles.descriptorRepeat.files
  and .profiles.functionDescriptor.files >= 1 and .profiles.functionDescriptor.variants == 2 * .profiles.functionDescriptor.files
  and .profiles.functionDescriptorDynamic.files >= 2 and .profiles.functionDescriptorDynamic.variants == 2 * .profiles.functionDescriptorDynamic.files
  and .profiles.enumerateIntrinsicIndex.files >= 1 and .profiles.enumerateIntrinsicIndex.variants == 2 * .profiles.enumerateIntrinsicIndex.files
  and .profiles.enumerateGlobalMap.files >= 1 and .profiles.enumerateGlobalMap.variants == 2 * .profiles.enumerateGlobalMap.files
  and .profiles.functionConsistency.files >= 2 and .profiles.functionConsistency.variants == 2 * .profiles.functionConsistency.files
  and .profiles.regExpConsistency.files >= 2 and .profiles.regExpConsistency.variants == 2 * .profiles.regExpConsistency.files
  and .profiles.objectPrototypeCall.files >= 2 and .profiles.objectPrototypeCall.variants == 2 * .profiles.objectPrototypeCall.files
  and .profiles.arrayLengthRestore.files >= 2 and .profiles.arrayLengthRestore.variants == 2 * .profiles.arrayLengthRestore.files
  and .profiles.arrayConfigGuard.files >= 1 and .profiles.arrayConfigGuard.variants == 2 * .profiles.arrayConfigGuard.files
  and .profiles.arrayHiddenIndex.files >= 1 and .profiles.arrayHiddenIndex.variants == 2 * .profiles.arrayHiddenIndex.files
  and .profiles.arrayPrototypeIndex.files >= 1 and .profiles.arrayPrototypeIndex.variants == 2 * .profiles.arrayPrototypeIndex.files
  and .profiles.arrayWritableProbe.files >= 1 and .profiles.arrayWritableProbe.variants == 2 * .profiles.arrayWritableProbe.files
  and .profiles.objectPreventGrowth.files >= 1 and .profiles.objectPreventGrowth.variants == 2 * .profiles.objectPreventGrowth.files
  and .profiles.dateInheritedProperty.files >= 1 and .profiles.dateInheritedProperty.variants == 2 * .profiles.dateInheritedProperty.files
  and .profiles.globalLockedShadow.files >= 1 and .profiles.globalLockedShadow.variants == 2 * .profiles.globalLockedShadow.files
  and .profiles.dateObjectIdentity.files >= 1 and .profiles.dateObjectIdentity.variants == 2 * .profiles.dateObjectIdentity.files
  and .profiles.argumentBagTag.files >= 1 and .profiles.argumentBagTag.variants == 2 * .profiles.argumentBagTag.files
  and .profiles.globalBagFailure.files >= 1 and .profiles.globalBagFailure.variants == 2 * .profiles.globalBagFailure.files
  and .profiles.errorReceiverBag.files >= 1 and .profiles.errorReceiverBag.variants == 2 * .profiles.errorReceiverBag.files
  and .profiles.errorCreateCopy.files >= 2 and .profiles.errorCreateCopy.variants == 2 * .profiles.errorCreateCopy.files
  and .profiles.documentFormHook.files >= 1 and .profiles.documentFormHook.variants == 2 * .profiles.documentFormHook.files
  and .profiles.dateAppearance.files >= 24 and .profiles.dateAppearance.variants == 2 * .profiles.dateAppearance.files
  and .profiles.dateConstantUse.files >= 4 and .profiles.dateConstantUse.variants == 2 * .profiles.dateConstantUse.files
  and .profiles.datePoison.files >= 7 and .profiles.datePoison.variants == 2 * .profiles.datePoison.files
  and .profiles.dateForward.files >= 5 and .profiles.dateForward.variants == 2 * .profiles.dateForward.files
  and .profiles.dateRelative.files >= 6 and .profiles.dateRelative.variants == 2 * .profiles.dateRelative.files
  and .profiles.dateStatics.files >= 6 and .profiles.dateStatics.variants == 2 * .profiles.dateStatics.files
  and .profiles.dateUtc.files >= 10 and .profiles.dateUtc.variants == 2 * .profiles.dateUtc.files
  and .profiles.datePrecision.files >= 3 and .profiles.datePrecision.variants == 2 * .profiles.datePrecision.files
  and .profiles.dateCopy.files >= 1 and .profiles.dateCopy.variants == 2 * .profiles.dateCopy.files
  and .profiles.dateFieldStop.files >= 2 and .profiles.dateFieldStop.variants == 2 * .profiles.dateFieldStop.files
  and .profiles.dateFieldLog.files >= 2 and .profiles.dateFieldLog.variants == 2 * .profiles.dateFieldLog.files
  and .profiles.dateSetGrid.files >= 15 and .profiles.dateSetGrid.variants == 2 * .profiles.dateSetGrid.files
  and .profiles.temporalDateInstantProperty.files >= 3 and .profiles.temporalDateInstantProperty.variants == 2 * .profiles.temporalDateInstantProperty.files
  and .profiles.temporalDateInstantConstructor.files >= 1 and .profiles.temporalDateInstantConstructor.variants == 2 * .profiles.temporalDateInstantConstructor.files
  and .profiles.temporalDateInstantBrand.files >= 2 and .profiles.temporalDateInstantBrand.variants == 2 * .profiles.temporalDateInstantBrand.files
  and .profiles.temporalDateInstant.files >= 2 and .profiles.temporalDateInstant.variants == 2 * .profiles.temporalDateInstant.files
  and .profiles.dateHint.files >= 12 and .profiles.dateHint.variants == 2 * .profiles.dateHint.files
  and .profiles.dateHintReject.files >= 2 and .profiles.dateHintReject.variants == 2 * .profiles.dateHintReject.files
  and .profiles.dateUnbound.files >= 2 and .profiles.dateUnbound.variants == 2 * .profiles.dateUnbound.files
  and .profiles.dateJSONAbrupt.files >= 2 and .profiles.dateJSONAbrupt.variants == 2 * .profiles.dateJSONAbrupt.files
  and .profiles.dateJSONTrack.files >= 3 and .profiles.dateJSONTrack.variants == 2 * .profiles.dateJSONTrack.files
  and .profiles.dateJSONBox.files >= 2 and .profiles.dateJSONBox.variants == 2 * .profiles.dateJSONBox.files
  and .profiles.dateISO.files >= 8 and .profiles.dateISO.variants == 2 * .profiles.dateISO.files
  and .profiles.dateNoSlot.files >= 6 and .profiles.dateNoSlot.variants == 2 * .profiles.dateNoSlot.files
  and .profiles.dateTimeClipValue.files >= 3 and .profiles.dateTimeClipValue.variants == 2 * .profiles.dateTimeClipValue.files
  and .profiles.dateLocalISO.files >= 1 and .profiles.dateLocalISO.variants == 2 * .profiles.dateLocalISO.files
  and .profiles.dateJSONResult.files >= 1 and .profiles.dateJSONResult.variants == 2 * .profiles.dateJSONResult.files
  and .profiles.dateDisplayInvalid.files >= 4 and .profiles.dateDisplayInvalid.variants == 2 * .profiles.dateDisplayInvalid.files
  and .profiles.dateEnglish.files >= 2 and .profiles.dateEnglish.variants == 2 * .profiles.dateEnglish.files
  and .profiles.dateDisplayYear.files >= 2 and .profiles.dateDisplayYear.variants == 2 * .profiles.dateDisplayYear.files
  and .profiles.dateDisplayYearZone.files >= 1 and .profiles.dateDisplayYearZone.variants == 2 * .profiles.dateDisplayYearZone.files
  and .profiles.dateParseLimit.files >= 1 and .profiles.dateParseLimit.variants == 2 * .profiles.dateParseLimit.files
  and .profiles.dateReduced.files >= 2 and .profiles.dateReduced.variants == 2 * .profiles.dateReduced.files
  and .profiles.proxyForward.files >= 8 and .profiles.proxyForward.variants == 2 * .profiles.proxyForward.files
  and .profiles.dateCoercion.files >= 3 and .profiles.dateCoercion.variants == 2 * .profiles.dateCoercion.files
  and .profiles.proxyDelegate.files >= 4 and .profiles.proxyDelegate.variants == 2 * .profiles.proxyDelegate.files
  and .profiles.proxyDelegateArray.files >= 2 and .profiles.proxyDelegateArray.variants == 2 * .profiles.proxyDelegateArray.files
  and .profiles.dateArgumentThrow.files >= 3 and .profiles.dateArgumentThrow.variants == 2 * .profiles.dateArgumentThrow.files
  and .profiles.dateArgumentLog.files >= 2 and .profiles.dateArgumentLog.variants == 2 * .profiles.dateArgumentLog.files
  and .profiles.proxyQuery.files >= 9 and .profiles.proxyQuery.variants == 2 * .profiles.proxyQuery.files
  and .profiles.proxyQueryArray.files >= 1 and .profiles.proxyQueryArray.variants == 2 * .profiles.proxyQueryArray.files
  and .profiles.dateArgumentObject.files >= 2 and .profiles.dateArgumentObject.variants == 2 * .profiles.dateArgumentObject.files
  and .profiles.dateArgumentBypass.files >= 1 and .profiles.dateArgumentBypass.variants == 2 * .profiles.dateArgumentBypass.files
  and .profiles.dateCallType.files >= 1 and .profiles.dateCallType.variants == 2 * .profiles.dateCallType.files
  and .profiles.dateSubclass.files >= 1 and .profiles.dateSubclass.variants == 2 * .profiles.dateSubclass.files
  and .profiles.proxyUpdate.files >= 5 and .profiles.proxyUpdate.variants == 2 * .profiles.proxyUpdate.files
  and .profiles.proxyUpdateArray.files >= 3 and .profiles.proxyUpdateArray.variants == 2 * .profiles.proxyUpdateArray.files
  and .profiles.datePattern.files >= 2 and .profiles.datePattern.variants == 2 * .profiles.datePattern.files
  and .profiles.proxyRemove.files >= 3 and .profiles.proxyRemove.variants == 2 * .profiles.proxyRemove.files
  and .profiles.proxyRemoveSloppy.files >= 1 and .profiles.proxyRemoveSloppy.variants == .profiles.proxyRemoveSloppy.files
  and .profiles.proxyRemoveStrict.files >= 1 and .profiles.proxyRemoveStrict.variants == .profiles.proxyRemoveStrict.files
  and .profiles.datePatternZone.files >= 2 and .profiles.datePatternZone.variants == 2 * .profiles.datePatternZone.files
  and .profiles.proxyInspect.files >= 1 and .profiles.proxyInspect.variants == 2 * .profiles.proxyInspect.files
  and .profiles.proxyInspectHelper.files >= 7 and .profiles.proxyInspectHelper.variants == 2 * .profiles.proxyInspectHelper.files
  and .profiles.proxyInspectArray.files >= 1 and .profiles.proxyInspectArray.variants == 2 * .profiles.proxyInspectArray.files
  and .profiles.dateYearZero.files >= 2 and .profiles.dateYearZero.variants == 2 * .profiles.dateYearZero.files
  and .profiles.proxyNames.files >= 1 and .profiles.proxyNames.variants == 2 * .profiles.proxyNames.files
  and .profiles.proxyNamesArray.files >= 3 and .profiles.proxyNamesArray.variants == 2 * .profiles.proxyNamesArray.files
  and .profiles.dateRoundTrip.files >= 1 and .profiles.dateRoundTrip.variants == 2 * .profiles.dateRoundTrip.files
  and .profiles.proxyRevoke.files >= 1 and .profiles.proxyRevoke.variants == .profiles.proxyRevoke.files
  and .profiles.stringPatternSearch.files >= 11 and .profiles.stringPatternSearch.variants == 2 * .profiles.stringPatternSearch.files
  and .profiles.stringPatternMatch.files >= 7 and .profiles.stringPatternMatch.variants == 2 * .profiles.stringPatternMatch.files
  and .profiles.stringPatternCursor.files >= 9 and .profiles.stringPatternCursor.variants == 2 * .profiles.stringPatternCursor.files
  and .profiles.stringPatternObject.files >= 10 and .profiles.stringPatternObject.variants == 2 * .profiles.stringPatternObject.files
  and .profiles.stringPatternBorrow.files >= 7 and .profiles.stringPatternBorrow.variants == 2 * .profiles.stringPatternBorrow.files
  and .profiles.stringPatternTemplate.files >= 14 and .profiles.stringPatternTemplate.variants == 2 * .profiles.stringPatternTemplate.files
  and .profiles.stringPatternCallback.files >= 4 and .profiles.stringPatternCallback.variants == 2 * .profiles.stringPatternCallback.files
  and .profiles.stringPatternOrder.files >= 4 and .profiles.stringPatternOrder.variants == 2 * .profiles.stringPatternOrder.files
  and .profiles.stringCodes.files >= 10 and .profiles.stringCodes.variants == 2 * .profiles.stringCodes.files
  and .profiles.stringCodeUnits.files >= 6 and .profiles.stringCodeUnits.variants == 2 * .profiles.stringCodeUnits.files
  and .profiles.stringCodeAlias.files >= 3 and .profiles.stringCodeAlias.variants == 2 * .profiles.stringCodeAlias.files
  and .profiles.stringCodeGetter.files >= 1 and .profiles.stringCodeGetter.variants == 2 * .profiles.stringCodeGetter.files
  and .profiles.stringCodeZero.files >= 1 and .profiles.stringCodeZero.variants == 2 * .profiles.stringCodeZero.files
  and .profiles.stringCodeHooks.files >= 1 and .profiles.stringCodeHooks.variants == 2 * .profiles.stringCodeHooks.files
  and .profiles.stringRaw.files >= 19 and .profiles.stringRaw.variants == 2 * .profiles.stringRaw.files
  and .profiles.stringRawGetter.files >= 3 and .profiles.stringRawGetter.variants == 2 * .profiles.stringRawGetter.files
  and .profiles.stringRawTag.files >= 4 and .profiles.stringRawTag.variants == 2 * .profiles.stringRawTag.files
  and .profiles.stringPatternPair.files >= 5 and .profiles.stringPatternPair.variants == 2 * .profiles.stringPatternPair.files
  and .profiles.stringPatternDirect.files >= 6 and .profiles.stringPatternDirect.variants == 2 * .profiles.stringPatternDirect.files
  and .profiles.stringReplacePlain.files >= 4 and .profiles.stringReplacePlain.variants == 2 * .profiles.stringReplacePlain.files
  and .profiles.stringReplaceConstruct.files >= 2 and .profiles.stringReplaceConstruct.variants == 2 * .profiles.stringReplaceConstruct.files
  and .profiles.stringReplaceGlobal.files >= 2 and .profiles.stringReplaceGlobal.variants == 2 * .profiles.stringReplaceGlobal.files
  and .profiles.stringReplaceThis.files >= 2 and .profiles.stringReplaceThis.variants == .profiles.stringReplaceThis.files
  and .profiles.stringReplaceCoerce.files >= 2 and .profiles.stringReplaceCoerce.variants == 2 * .profiles.stringReplaceCoerce.files
  and .profiles.stringMatchGroups.files >= 2 and .profiles.stringMatchGroups.variants == 2 * .profiles.stringMatchGroups.files
  and .profiles.stringSplitFault.files >= 3 and .profiles.stringSplitFault.variants == 2 * .profiles.stringSplitFault.files
  and .profiles.stringSplitTagged.files >= 2 and .profiles.stringSplitTagged.variants == 2 * .profiles.stringSplitTagged.files
  and .profiles.stringSplitConstruct.files >= 1 and .profiles.stringSplitConstruct.variants == 2 * .profiles.stringSplitConstruct.files
  and .profiles.stringNestedSpan.files >= 2 and .profiles.stringNestedSpan.variants == 2 * .profiles.stringNestedSpan.files
  and .profiles.stringSpanCalls.files >= 2 and .profiles.stringSpanCalls.variants == 2 * .profiles.stringSpanCalls.files
  and .profiles.stringMethodArity.files >= 1 and .profiles.stringMethodArity.variants == 2 * .profiles.stringMethodArity.files
  and .profiles.stringMethodProbe.files >= 1 and .profiles.stringMethodProbe.variants == 2 * .profiles.stringMethodProbe.files
  and .profiles.stringArrayIndex.files >= 2 and .profiles.stringArrayIndex.variants == 2 * .profiles.stringArrayIndex.files
  and .profiles.stringIndexHooks.files >= 2 and .profiles.stringIndexHooks.variants == 2 * .profiles.stringIndexHooks.files
  and .profiles.stringContextReplace.files >= 1 and .profiles.stringContextReplace.variants == 2 * .profiles.stringContextReplace.files
  and .profiles.stringAtPrimitive.files >= 1 and .profiles.stringAtPrimitive.variants == 2 * .profiles.stringAtPrimitive.files
  and .profiles.stringSplitPower.files >= 2 and .profiles.stringSplitPower.variants == 2 * .profiles.stringSplitPower.files
  and .profiles.stringNumberSplitPower.files >= 2 and .profiles.stringNumberSplitPower.variants == 2 * .profiles.stringNumberSplitPower.files
  and .profiles.stringFunctionSpan.files >= 2 and .profiles.stringFunctionSpan.variants == 2 * .profiles.stringFunctionSpan.files
  and .profiles.stringBoundMatch.files >= 1 and .profiles.stringBoundMatch.variants == 2 * .profiles.stringBoundMatch.files
  and .profiles.stringBoundSplit.files >= 1 and .profiles.stringBoundSplit.variants == 2 * .profiles.stringBoundSplit.files
  and .profiles.regExpCharacterClasses.files >= 12 and .profiles.regExpCharacterClasses.variants == 2 * .profiles.regExpCharacterClasses.files
  and .profiles.regExpDirectional.files >= 14 and .profiles.regExpDirectional.variants == 2 * .profiles.regExpDirectional.files
  and .profiles.regExpDirectionalVar.files >= 2 and .profiles.regExpDirectionalVar.variants == 2 * .profiles.regExpDirectionalVar.files
  and .profiles.regExpMeasured.files >= 2 and .profiles.regExpMeasured.variants == 2 * .profiles.regExpMeasured.files
  and .profiles.regExpReferences.files >= 4 and .profiles.regExpReferences.variants == 2 * .profiles.regExpReferences.files
  and .profiles.regExpPairKeys.files >= 4 and .profiles.regExpPairKeys.variants == 2 * .profiles.regExpPairKeys.files
  and .profiles.regExpResultProbe.files >= 2 and .profiles.regExpResultProbe.variants == 2 * .profiles.regExpResultProbe.files
  and .profiles.regExpOwnGroups.files >= 2 and .profiles.regExpOwnGroups.variants == 2 * .profiles.regExpOwnGroups.files
  and .profiles.regExpGroupOrder.files >= 2 and .profiles.regExpGroupOrder.variants == 2 * .profiles.regExpGroupOrder.files
  and .profiles.regExpMatchSlots.files >= 2 and .profiles.regExpMatchSlots.variants == 2 * .profiles.regExpMatchSlots.files
  and .profiles.regExpMatchDepth.files >= 2 and .profiles.regExpMatchDepth.variants == 2 * .profiles.regExpMatchDepth.files
  and .profiles.regExpNamedSeparator.files >= 1 and .profiles.regExpNamedSeparator.variants == 2 * .profiles.regExpNamedSeparator.files
  and .profiles.regExpNamedIterator.files >= 1 and .profiles.regExpNamedIterator.variants == 2 * .profiles.regExpNamedIterator.files
  and .profiles.stringCasePlane.files >= 1 and .profiles.stringCasePlane.variants == 2 * .profiles.stringCasePlane.files
  and .profiles.emojiSets.files >= 8 and .profiles.emojiSets.variants == 2 * .profiles.emojiSets.files
  and .profiles.emojiSetsNew.files >= 5 and .profiles.emojiSetsNew.variants == 2 * .profiles.emojiSetsNew.files
  and .profiles.speciesMeta.files >= 2 and .profiles.speciesMeta.variants == 2 * .profiles.speciesMeta.files
  and .profiles.speciesIdentity.files >= 3 and .profiles.speciesIdentity.variants == 2 * .profiles.speciesIdentity.files
  and .profiles.regExpReceiver.files >= 4 and .profiles.regExpReceiver.variants == 2 * .profiles.regExpReceiver.files
  and .profiles.stringGetMethod.files >= 2 and .profiles.stringGetMethod.variants == 2 * .profiles.stringGetMethod.files
  and .profiles.stringGetMethodCompare.files >= 1 and .profiles.stringGetMethodCompare.variants == 2 * .profiles.stringGetMethodCompare.files
  and .profiles.stringGetMethodDeep.files >= 1 and .profiles.stringGetMethodDeep.variants == 2 * .profiles.stringGetMethodDeep.files
  and .profiles.regExpUnicodeRows.files >= 4 and .profiles.regExpUnicodeRows.variants == 2 * .profiles.regExpUnicodeRows.files
  and .profiles.regExpCaptureReset.files >= 4 and .profiles.regExpCaptureReset.variants == 2 * .profiles.regExpCaptureReset.files
  and .profiles.regExpFoldClass.files >= 3 and .profiles.regExpFoldClass.variants == 2 * .profiles.regExpFoldClass.files
  and .profiles.regExpFoldEdge.files >= 1 and .profiles.regExpFoldEdge.variants == 2 * .profiles.regExpFoldEdge.files
  and .profiles.regExpFoldMatrix.files >= 1 and .profiles.regExpFoldMatrix.variants == 2 * .profiles.regExpFoldMatrix.files
  and .profiles.regExpFoldIntervals.files >= 1 and .profiles.regExpFoldIntervals.variants == 2 * .profiles.regExpFoldIntervals.files
  and .profiles.regExpCaseProbe.files >= 1 and .profiles.regExpCaseProbe.variants == 2 * .profiles.regExpCaseProbe.files
  and .profiles.regExpCaseTable.files >= 1 and .profiles.regExpCaseTable.variants == 2 * .profiles.regExpCaseTable.files
  and .profiles.regExpStrictReset.files >= 2 and .profiles.regExpStrictReset.variants == 2 * .profiles.regExpStrictReset.files
  and .profiles.regExpGlobalUpdate.files >= 1 and .profiles.regExpGlobalUpdate.variants == 2 * .profiles.regExpGlobalUpdate.files
  and .profiles.regExpReplaceCounter.files >= 1 and .profiles.regExpReplaceCounter.variants == 2 * .profiles.regExpReplaceCounter.files
  and .profiles.regExpCallableResult.files >= 1 and .profiles.regExpCallableResult.variants == 2 * .profiles.regExpCallableResult.files
  and .profiles.regExpExecFallback.files >= 1 and .profiles.regExpExecFallback.variants == 2 * .profiles.regExpExecFallback.files
  and .profiles.regExpExecIdentity.files >= 1 and .profiles.regExpExecIdentity.variants == 2 * .profiles.regExpExecIdentity.files
  and .profiles.regExpFrozen.files >= 1 and .profiles.regExpFrozen.variants == 2 * .profiles.regExpFrozen.files
  and .profiles.regExpIndexCounter.files >= 1 and .profiles.regExpIndexCounter.variants == 2 * .profiles.regExpIndexCounter.files
  and .profiles.regExpCompileCommit.files >= 1 and .profiles.regExpCompileCommit.variants == 2 * .profiles.regExpCompileCommit.files
  and .profiles.regExpLiveCursor.files >= 2 and .profiles.regExpLiveCursor.variants == 2 * .profiles.regExpLiveCursor.files
  and .profiles.regExpFlagHook.files >= 1 and .profiles.regExpFlagHook.variants == 2 * .profiles.regExpFlagHook.files
  and .profiles.regExpStickyChain.files >= 2 and .profiles.regExpStickyChain.variants == 2 * .profiles.regExpStickyChain.files
  and .profiles.regExpExecMatrix.files >= 1 and .profiles.regExpExecMatrix.variants == 2 * .profiles.regExpExecMatrix.files
  and .profiles.regExpReplaceCompile.files >= 1 and .profiles.regExpReplaceCompile.variants == 2 * .profiles.regExpReplaceCompile.files
  and .profiles.regExpReplaceGetter.files >= 1 and .profiles.regExpReplaceGetter.variants == 2 * .profiles.regExpReplaceGetter.files
  and .profiles.regExpFlagSwap.files >= 1 and .profiles.regExpFlagSwap.variants == 2 * .profiles.regExpFlagSwap.files
  and .profiles.regExpSplitSwap.files >= 1 and .profiles.regExpSplitSwap.variants == 2 * .profiles.regExpSplitSwap.files
  and .profiles.regExpSplitDeleted.files >= 1 and .profiles.regExpSplitDeleted.variants == 2 * .profiles.regExpSplitDeleted.files
  and .profiles.regExpSplitIsRegExp.files >= 1 and .profiles.regExpSplitIsRegExp.variants == 2 * .profiles.regExpSplitIsRegExp.files
  and .profiles.regExpSplitBorrowed.files >= 1 and .profiles.regExpSplitBorrowed.variants == 2 * .profiles.regExpSplitBorrowed.files
  and .profiles.regExpSplitOvershoot.files >= 1 and .profiles.regExpSplitOvershoot.variants == 2 * .profiles.regExpSplitOvershoot.files
  and .profiles.regExpSplitInherited.files >= 1 and .profiles.regExpSplitInherited.variants == 2 * .profiles.regExpSplitInherited.files
  and .profiles.regExpTestCursor.files >= 1 and .profiles.regExpTestCursor.variants == 2 * .profiles.regExpTestCursor.files
  and .profiles.regExpTestTrailing.files >= 1 and .profiles.regExpTestTrailing.variants == 2 * .profiles.regExpTestTrailing.files
  and .profiles.regExpInventory.files >= 1 and .profiles.regExpInventory.variants == 2 * .profiles.regExpInventory.files
  and .profiles.regExpFlagViews.files >= 1 and .profiles.regExpFlagViews.variants == 2 * .profiles.regExpFlagViews.files
  and .profiles.regExpFlagEntries.files >= 1 and .profiles.regExpFlagEntries.variants == 2 * .profiles.regExpFlagEntries.files
  and .profiles.regExpFlagArgument.files >= 1 and .profiles.regExpFlagArgument.variants == 2 * .profiles.regExpFlagArgument.files
  and .profiles.regExpReparse.files >= 1 and .profiles.regExpReparse.variants == 2 * .profiles.regExpReparse.files
  and .profiles.regExpArity.files >= 1 and .profiles.regExpArity.variants == 2 * .profiles.regExpArity.files
  and .profiles.regExpVarTest.files >= 1 and .profiles.regExpVarTest.variants == 2 * .profiles.regExpVarTest.files
  and .profiles.regExpClassCapture.files >= 1 and .profiles.regExpClassCapture.variants == 2 * .profiles.regExpClassCapture.files
  and .profiles.regExpSpaceProbe.files >= 1 and .profiles.regExpSpaceProbe.variants == 2 * .profiles.regExpSpaceProbe.files
  and .profiles.regExpStickyTable.files >= 1 and .profiles.regExpStickyTable.variants == 2 * .profiles.regExpStickyTable.files
  and .profiles.regExpSymbolCall.files >= 3 and .profiles.regExpSymbolCall.variants == 2 * .profiles.regExpSymbolCall.files
  and .profiles.regExpSymbolSplit.files >= 1 and .profiles.regExpSymbolSplit.variants == 2 * .profiles.regExpSymbolSplit.files
  and .profiles.regExpCursorStore.files >= 1 and .profiles.regExpCursorStore.variants == 2 * .profiles.regExpCursorStore.files
  and .profiles.regExpCartesian.files >= 1 and .profiles.regExpCartesian.variants == 2 * .profiles.regExpCartesian.files
  and .profiles.regExpLineTable.files >= 1 and .profiles.regExpLineTable.variants == 2 * .profiles.regExpLineTable.files
  and .profiles.stringNormalMethod.files >= 3 and .profiles.stringNormalMethod.variants == 2 * .profiles.stringNormalMethod.files
  and .profiles.stringNormalArgument.files >= 1 and .profiles.stringNormalArgument.variants == 2 * .profiles.stringNormalArgument.files
  and .profiles.regExpSearchTrace.files >= 1 and .profiles.regExpSearchTrace.variants == 2 * .profiles.regExpSearchTrace.files
  and .profiles.stringIntrinsicCall.files >= 1 and .profiles.stringIntrinsicCall.variants == 2 * .profiles.stringIntrinsicCall.files
  and .profiles.stringProtocolOverride.files >= 4 and .profiles.stringProtocolOverride.variants == 2 * .profiles.stringProtocolOverride.files
  and .profiles.regExpMatchEvents.files >= 1 and .profiles.regExpMatchEvents.variants == 2 * .profiles.regExpMatchEvents.files
  and .profiles.regExpArrayWatcher.files >= 1 and .profiles.regExpArrayWatcher.variants == 2 * .profiles.regExpArrayWatcher.files
  and .profiles.regExpGroupArgument.files >= 1 and .profiles.regExpGroupArgument.variants == 2 * .profiles.regExpGroupArgument.files
  and .profiles.regExpDollarSuffix.files >= 1 and .profiles.regExpDollarSuffix.variants == 2 * .profiles.regExpDollarSuffix.files
  and .profiles.stringSplitInputs.files >= 1 and .profiles.stringSplitInputs.variants == 2 * .profiles.stringSplitInputs.files
  and .profiles.stringSplitLog.files >= 1 and .profiles.stringSplitLog.variants == 2 * .profiles.stringSplitLog.files
  and .profiles.stringUnusedFlags.files >= 1 and .profiles.stringUnusedFlags.variants == 2 * .profiles.stringUnusedFlags.files
  and .profiles.stringLookahead.files >= 1 and .profiles.stringLookahead.variants == 2 * .profiles.stringLookahead.files
  and .profiles.stringSearchUnits.files >= 1 and .profiles.stringSearchUnits.variants == 2 * .profiles.stringSearchUnits.files
  and .profiles.stringSpaceTrim.files >= 1 and .profiles.stringSpaceTrim.variants == 2 * .profiles.stringSpaceTrim.files
  and .profiles.regExpNewTarget.files >= 1 and .profiles.regExpNewTarget.variants == 2 * .profiles.regExpNewTarget.files
  and .profiles.regExpRangeEval.files >= 1 and .profiles.regExpRangeEval.variants == 2 * .profiles.regExpRangeEval.files
  and .profiles.regExpRawUnits.files >= 2 and .profiles.regExpRawUnits.variants == 2 * .profiles.regExpRawUnits.files
  and .profiles.regExpUnitEscape.files >= 2 and .profiles.regExpUnitEscape.variants == 2 * .profiles.regExpUnitEscape.files
  and .profiles.regExpPointReference.files >= 1 and .profiles.regExpPointReference.variants == 2 * .profiles.regExpPointReference.files
  and .profiles.regExpUGrammar.files >= 1 and .profiles.regExpUGrammar.variants == 2 * .profiles.regExpUGrammar.files
  and .profiles.stringAdvanceIndex.files >= 1 and .profiles.stringAdvanceIndex.variants == 2 * .profiles.stringAdvanceIndex.files
  and .profiles.stringFrameCalls.files >= 1 and .profiles.stringFrameCalls.variants == 2 * .profiles.stringFrameCalls.files
  and .profiles.stringRawAssign.files >= 1 and .profiles.stringRawAssign.variants == 2 * .profiles.stringRawAssign.files
  and .profiles.stringIteratorForeign.files >= 1 and .profiles.stringIteratorForeign.variants == 2 * .profiles.stringIteratorForeign.files
  and .profiles.stringPointApply.files >= 1 and .profiles.stringPointApply.variants == 2 * .profiles.stringPointApply.files
  and .profiles.regExpPrototypeForeign.files >= 1 and .profiles.regExpPrototypeForeign.variants == 2 * .profiles.regExpPrototypeForeign.files
  and .profiles.regExpPrototypeSurface.files >= 1 and .profiles.regExpPrototypeSurface.variants == 2 * .profiles.regExpPrototypeSurface.files
  and .profiles.stringSplitSequence.files >= 1 and .profiles.stringSplitSequence.variants == 2 * .profiles.stringSplitSequence.files
  and .profiles.stringThisFailure.files >= 1 and .profiles.stringThisFailure.variants == 2 * .profiles.stringThisFailure.files
  and .profiles.stringDefaultHint.files >= 1 and .profiles.stringDefaultHint.variants == 2 * .profiles.stringDefaultHint.files
  and .profiles.stringPaddingLoop.files >= 1 and .profiles.stringPaddingLoop.variants == 2 * .profiles.stringPaddingLoop.files
  and .profiles.regExpInstanceStorage.files >= 1 and .profiles.regExpInstanceStorage.variants == 2 * .profiles.regExpInstanceStorage.files
  and .profiles.regExpNegativeIndex.files >= 1 and .profiles.regExpNegativeIndex.variants == 2 * .profiles.regExpNegativeIndex.files
  and .profiles.regExpDuckSearch.files >= 1 and .profiles.regExpDuckSearch.variants == 2 * .profiles.regExpDuckSearch.files
  and .profiles.regExpDuckApply.files >= 1 and .profiles.regExpDuckApply.variants == 2 * .profiles.regExpDuckApply.files
  and .profiles.regExpExecOrder.files >= 1 and .profiles.regExpExecOrder.variants == 2 * .profiles.regExpExecOrder.files
  and .profiles.stringPointBulk.files >= 1 and .profiles.stringPointBulk.variants == 2 * .profiles.stringPointBulk.files
  and .profiles.stringSplitEval.files >= 1 and .profiles.stringSplitEval.variants == 2 * .profiles.stringSplitEval.files
  and .profiles.stringBraced.files >= 1 and .profiles.stringBraced.variants == 2 * .profiles.stringBraced.files
  and .profiles.regExpBraced.files >= 2 and .profiles.regExpBraced.variants == 2 * .profiles.regExpBraced.files
  and .profiles.regExpSplitTrace.files >= 1 and .profiles.regExpSplitTrace.variants == 2 * .profiles.regExpSplitTrace.files
  and .profiles.regExpReplaceTrace.files >= 1 and .profiles.regExpReplaceTrace.variants == 2 * .profiles.regExpReplaceTrace.files
  and .profiles.descriptorFlow.files >= 18 and .profiles.descriptorFlow.variants == 2 * .profiles.descriptorFlow.files
  and .profiles.descriptorFlowHelper.files >= 14 and .profiles.descriptorFlowHelper.variants == 2 * .profiles.descriptorFlowHelper.files
  and .profiles.statementPair.files >= 32 and .profiles.statementPair.variants == 2 * .profiles.statementPair.files
  and .profiles.typedCallbackLength.files >= 18 and .profiles.typedCallbackLength.variants == 2 * .profiles.typedCallbackLength.files
  and .profiles.typedCallbackCount.files >= 4 and .profiles.typedCallbackCount.variants == 2 * .profiles.typedCallbackCount.files
  and .profiles.statementPairEval.files >= 32 and .profiles.statementPairEval.variants == 2 * .profiles.statementPairEval.files
  and .profiles.freshSeal.files >= 30 and .profiles.freshSeal.variants == 2 * .profiles.freshSeal.files
  and .profiles.freshSealDynamic.files >= 6 and .profiles.freshSealDynamic.variants == 2 * .profiles.freshSealDynamic.files
  and .profiles.typedCallbackChange.files >= 28 and .profiles.typedCallbackChange.variants == 2 * .profiles.typedCallbackChange.files
  and .profiles.typedCallbackDetach.files >= 12 and .profiles.typedCallbackDetach.variants == 2 * .profiles.typedCallbackDetach.files
  and .profiles.typedPredicateDetach.files >= 8 and .profiles.typedPredicateDetach.variants == 2 * .profiles.typedPredicateDetach.files
  and .profiles.typedCallbackPredicate.files >= 8 and .profiles.typedCallbackPredicate.variants == 2 * .profiles.typedCallbackPredicate.files
  and .profiles.literalSpace.files >= 25 and .profiles.literalSpace.variants == 2 * .profiles.literalSpace.files
  and .profiles.boundInvocation.files >= 29 and .profiles.boundInvocation.variants == 2 * .profiles.boundInvocation.files
  and .profiles.computedAsync.files >= 9 and .profiles.computedAsync.variants == 2 * .profiles.computedAsync.files
  and .profiles.typedSpeciesGate.files >= 46 and .profiles.typedSpeciesGate.variants == 2 * .profiles.typedSpeciesGate.files
  and .profiles.boundSurface.files >= 25 and .profiles.boundSurface.variants == 2 * .profiles.boundSurface.files
  and .profiles.computedPower.files >= 18 and .profiles.computedPower.variants == 2 * .profiles.computedPower.files
  and .profiles.temporalIncrement.files >= 34 and .profiles.temporalIncrement.variants == 2 * .profiles.temporalIncrement.files
  and .profiles.typedSpeciesDefault.files >= 24 and .profiles.typedSpeciesDefault.variants == 2 * .profiles.typedSpeciesDefault.files
  and .profiles.typedSpeciesInherited.files >= 8 and .profiles.typedSpeciesInherited.variants == 2 * .profiles.typedSpeciesInherited.files
  and .profiles.forwardReceiver.files >= 4 and .profiles.forwardReceiver.variants == 2 * .profiles.forwardReceiver.files
  and .profiles.forwardReceiverDynamic.files >= 22 and .profiles.forwardReceiverDynamic.variants == 2 * .profiles.forwardReceiverDynamic.files
  and .profiles.forwardReceiverSloppy.files >= 8 and .profiles.forwardReceiverSloppy.variants == .profiles.forwardReceiverSloppy.files
  and .profiles.forwardReceiverDynamicSloppy.files >= 2 and .profiles.forwardReceiverDynamicSloppy.variants == .profiles.forwardReceiverDynamicSloppy.files
  and .profiles.asyncPrivateCall.files >= 8 and .profiles.asyncPrivateCall.variants == 2 * .profiles.asyncPrivateCall.files
  and .profiles.forwardArguments.files >= 20 and .profiles.forwardArguments.variants == 2 * .profiles.forwardArguments.files
  and .profiles.typedSpeciesResize.files >= 6 and .profiles.typedSpeciesResize.variants == 2 * .profiles.typedSpeciesResize.files
  and .profiles.accessorCapture.files >= 1 and .profiles.accessorCapture.variants == 2 * .profiles.accessorCapture.files
  and .profiles.typedSpeciesCount.files >= 12 and .profiles.typedSpeciesCount.variants == 2 * .profiles.typedSpeciesCount.files
  and .profiles.functionGate.files >= 20 and .profiles.functionGate.variants == 2 * .profiles.functionGate.files
  and .profiles.functionGateDynamic.files >= 6 and .profiles.functionGateDynamic.variants == 2 * .profiles.functionGateDynamic.files
  and .profiles.computedOrder.files >= 17 and .profiles.computedOrder.variants == 2 * .profiles.computedOrder.files
  and .profiles.typedSpeciesIdentity.files >= 16 and .profiles.typedSpeciesIdentity.variants == 2 * .profiles.typedSpeciesIdentity.files
  and .profiles.forwardFailure.files >= 4 and .profiles.forwardFailure.variants == 2 * .profiles.forwardFailure.files
  and .profiles.forwardFailureRealm.files >= 2 and .profiles.forwardFailureRealm.variants == 2 * .profiles.forwardFailureRealm.files
  and .profiles.computedReserved.files >= 15 and .profiles.computedReserved.variants == 2 * .profiles.computedReserved.files
  and .profiles.typedSpeciesDestination.files >= 6 and .profiles.typedSpeciesDestination.variants == 2 * .profiles.typedSpeciesDestination.files
  and .profiles.functionThisStrict.files >= 6 and .profiles.functionThisStrict.variants == .profiles.functionThisStrict.files
  and .profiles.functionThisRealm.files >= 2 and .profiles.functionThisRealm.variants == 2 * .profiles.functionThisRealm.files
  and .profiles.computedAccess.files >= 8 and .profiles.computedAccess.variants == 2 * .profiles.computedAccess.files
  and .profiles.typedRABCallback.files >= 22 and .profiles.typedRABCallback.variants == 2 * .profiles.typedRABCallback.files
  and .profiles.computedHome.files >= 3 and .profiles.computedHome.variants == 2 * .profiles.computedHome.files
  and .profiles.typedRABIterator.files >= 6 and .profiles.typedRABIterator.variants == 2 * .profiles.typedRABIterator.files
  and .profiles.functionInstance.files >= 8 and .profiles.functionInstance.variants == 2 * .profiles.functionInstance.files
  and .profiles.computedCoerce.files >= 4 and .profiles.computedCoerce.variants == 2 * .profiles.computedCoerce.files
  and .profiles.applyEffects.files >= 5 and .profiles.applyEffects.variants == 2 * .profiles.applyEffects.files
  and .profiles.applyEffectsRest.files >= 1 and .profiles.applyEffectsRest.variants == 2 * .profiles.applyEffectsRest.files
  and .profiles.dynamicFunction.files >= 34 and .profiles.dynamicFunction.variants == 2 * .profiles.dynamicFunction.files
  and .profiles.computedNumeric.files >= 1 and .profiles.computedNumeric.variants == 2 * .profiles.computedNumeric.files
  and .profiles.typedAttempt.files >= 11 and .profiles.typedAttempt.variants == 2 * .profiles.typedAttempt.files
  and .profiles.dynamicLength.files >= 9 and .profiles.dynamicLength.variants == 2 * .profiles.dynamicLength.files
  and .profiles.dynamicLengthHelper.files >= 5 and .profiles.dynamicLengthHelper.variants == 2 * .profiles.dynamicLengthHelper.files
  and .profiles.typedViewLength.files >= 12 and .profiles.typedViewLength.variants == 2 * .profiles.typedViewLength.files
  and .profiles.relationOrder.files >= 30 and .profiles.relationOrder.variants == 2 * .profiles.relationOrder.files
  and .profiles.relationOrderSloppy.files >= 2 and .profiles.relationOrderSloppy.variants == .profiles.relationOrderSloppy.files
  and .profiles.keyIteration.files >= 29 and .profiles.keyIteration.variants == 2 * .profiles.keyIteration.files
  and .profiles.typedCtorProto.files >= 34 and .profiles.typedCtorProto.variants == 2 * .profiles.typedCtorProto.files
  and .profiles.typedCtorRealm.files >= 12 and .profiles.typedCtorRealm.variants == 2 * .profiles.typedCtorRealm.files
  and .profiles.relationCode.files >= 16 and .profiles.relationCode.variants == 2 * .profiles.relationCode.files
  and .profiles.keySequence.files >= 11 and .profiles.keySequence.variants == 2 * .profiles.keySequence.files
  and .profiles.relationMethod.files >= 9 and .profiles.relationMethod.variants == 2 * .profiles.relationMethod.files
  and .profiles.temporalObserved.files >= 20 and .profiles.temporalObserved.variants == 2 * .profiles.temporalObserved.files
  and .profiles.typedCtorNew.files >= 36 and .profiles.typedCtorNew.variants == 2 * .profiles.typedCtorNew.files
  and .profiles.keyOperand.files >= 24 and .profiles.keyOperand.variants == 2 * .profiles.keyOperand.files
  and .profiles.relationBrand.files >= 9 and .profiles.relationBrand.variants == 2 * .profiles.relationBrand.files
  and .profiles.relationBrandSloppy.files >= 1 and .profiles.relationBrandSloppy.variants == .profiles.relationBrandSloppy.files
  and .profiles.relationRhs.files >= 2 and .profiles.relationRhs.variants == 2 * .profiles.relationRhs.files
  and .profiles.arrayShadow.files >= 25 and .profiles.arrayShadow.variants == 2 * .profiles.arrayShadow.files
  and .profiles.typedCtorBuffer.files >= 68 and .profiles.typedCtorBuffer.variants == 2 * .profiles.typedCtorBuffer.files
  and .profiles.typedCtorDetach.files >= 6 and .profiles.typedCtorDetach.variants == 2 * .profiles.typedCtorDetach.files
  and .profiles.temporalFieldOrder.files >= 12 and .profiles.temporalFieldOrder.variants == 2 * .profiles.temporalFieldOrder.files
  and .profiles.asyncRelationBrand.files >= 1 and .profiles.asyncRelationBrand.variants == 2 * .profiles.asyncRelationBrand.files
  and .profiles.lengthOperand.files >= 14 and .profiles.lengthOperand.variants == 2 * .profiles.lengthOperand.files
  and .profiles.typedCtorIndex.files >= 10 and .profiles.typedCtorIndex.variants == 2 * .profiles.typedCtorIndex.files
  and .profiles.descriptorLine.files >= 15 and .profiles.descriptorLine.variants == 2 * .profiles.descriptorLine.files
  and .profiles.descriptorFactory.files >= 19 and .profiles.descriptorFactory.variants == 2 * .profiles.descriptorFactory.files
  and .profiles.descriptorFactoryHelper.files >= 1 and .profiles.descriptorFactoryHelper.variants == 2 * .profiles.descriptorFactoryHelper.files
  and .profiles.literalMethod.files >= 14 and .profiles.literalMethod.variants == 2 * .profiles.literalMethod.files
  and .profiles.literalMethodSloppy.files >= 11 and .profiles.literalMethodSloppy.variants == .profiles.literalMethodSloppy.files
  and .profiles.typedSearch.files >= 63 and .profiles.typedSearch.variants == 2 * .profiles.typedSearch.files
  and .profiles.typedSearchDetach.files >= 12 and .profiles.typedSearchDetach.variants == 2 * .profiles.typedSearchDetach.files
  and .profiles.strictCaller.files >= 19 and .profiles.strictCaller.variants == .profiles.strictCaller.files
  and .profiles.strictCallerEval.files >= 4 and .profiles.strictCallerEval.variants == .profiles.strictCallerEval.files
  and .profiles.literalSuper.files >= 8 and .profiles.literalSuper.variants == 2 * .profiles.literalSuper.files
  and .profiles.temporalDefault.files >= 18 and .profiles.temporalDefault.variants == 2 * .profiles.temporalDefault.files
  and .profiles.temporalDefaultHelper.files >= 13 and .profiles.temporalDefaultHelper.variants == 2 * .profiles.temporalDefaultHelper.files
  and .profiles.asyncLiteralSuper.files >= 2 and .profiles.asyncLiteralSuper.variants == 2 * .profiles.asyncLiteralSuper.files
  and .profiles.typedSearchNaN.files >= 3 and .profiles.typedSearchNaN.variants == 2 * .profiles.typedSearchNaN.files
  and .profiles.descriptorBag.files >= 21 and .profiles.descriptorBag.variants == 2 * .profiles.descriptorBag.files
  and .profiles.typedStaticGate.files >= 37 and .profiles.typedStaticGate.variants == 2 * .profiles.typedStaticGate.files
  and .profiles.literalKeys.files >= 6 and .profiles.literalKeys.variants == 2 * .profiles.literalKeys.files
  and .profiles.literalKeysSloppy.files >= 6 and .profiles.literalKeysSloppy.variants == .profiles.literalKeysSloppy.files
  and .profiles.descriptorMirror.files >= 20 and .profiles.descriptorMirror.variants == 2 * .profiles.descriptorMirror.files
  and .profiles.literalProto.files >= 4 and .profiles.literalProto.variants == 2 * .profiles.literalProto.files
  and .profiles.temporalOverflow.files >= 20 and .profiles.temporalOverflow.variants == 2 * .profiles.temporalOverflow.files
  and .profiles.literalWithSloppy.files >= 2 and .profiles.literalWithSloppy.variants == .profiles.literalWithSloppy.files
  and .profiles.typedStaticValues.files >= 30 and .profiles.typedStaticValues.variants == 2 * .profiles.typedStaticValues.files
  and .profiles.literalParamsSloppy.files >= 4 and .profiles.literalParamsSloppy.variants == .profiles.literalParamsSloppy.files
  and .profiles.descriptorReceiver.files >= 26 and .profiles.descriptorReceiver.variants == 2 * .profiles.descriptorReceiver.files
  and .profiles.descriptorReceiverHelper.files >= 2 and .profiles.descriptorReceiverHelper.variants == 2 * .profiles.descriptorReceiverHelper.files
  and .profiles.typedStaticMap.files >= 4 and .profiles.typedStaticMap.variants == 2 * .profiles.typedStaticMap.files
  and .profiles.typedStaticMapSloppy.files >= 2 and .profiles.typedStaticMapSloppy.variants == .profiles.typedStaticMapSloppy.files
  and .profiles.typedStaticMapStrict.files >= 2 and .profiles.typedStaticMapStrict.variants == .profiles.typedStaticMapStrict.files
  and .profiles.prototypeObservation.files >= 16 and .profiles.prototypeObservation.variants == 2 * .profiles.prototypeObservation.files
  and .profiles.prototypeObservationHelper.files >= 4 and .profiles.prototypeObservationHelper.variants == 2 * .profiles.prototypeObservationHelper.files
  and .profiles.literalCopyProperty.files >= 2 and .profiles.literalCopyProperty.variants == 2 * .profiles.literalCopyProperty.files
  and .profiles.literalCopy.files >= 4 and .profiles.literalCopy.variants == 2 * .profiles.literalCopy.files
  and .profiles.typedStaticCustom.files >= 8 and .profiles.typedStaticCustom.variants == 2 * .profiles.typedStaticCustom.files
  and .profiles.literalBigInt.files >= 1 and .profiles.literalBigInt.variants == 2 * .profiles.literalBigInt.files
  and .profiles.prototypeChain.files >= 8 and .profiles.prototypeChain.variants == 2 * .profiles.prototypeChain.files
  and .profiles.prototypeChainHelper.files >= 2 and .profiles.prototypeChainHelper.variants == 2 * .profiles.prototypeChainHelper.files
  and .profiles.typedStaticAbrupt.files >= 4 and .profiles.typedStaticAbrupt.variants == 2 * .profiles.typedStaticAbrupt.files
  and .profiles.descriptorRecoveryHelper.files >= 43 and .profiles.descriptorRecoveryHelper.variants == 2 * .profiles.descriptorRecoveryHelper.files
  and .profiles.callMember.files >= 7 and .profiles.callMember.variants == 2 * .profiles.callMember.files
  and .profiles.callMemberSloppy.files >= 1 and .profiles.callMemberSloppy.variants == .profiles.callMemberSloppy.files
  and .profiles.descriptorHidden.files >= 12 and .profiles.descriptorHidden.variants == 2 * .profiles.descriptorHidden.files
  and .profiles.callInvalid.files >= 22 and .profiles.callInvalid.variants == 2 * .profiles.callInvalid.files
  and .profiles.temporalFactoryOption.files >= 8 and .profiles.temporalFactoryOption.variants == 2 * .profiles.temporalFactoryOption.files;

def typedArraysAndOperators:
  .profiles.temporalAccessor.files >= 87 and .profiles.temporalAccessor.variants == 2 * .profiles.temporalAccessor.files
  and .profiles.temporalStringOption.files >= 82 and .profiles.temporalStringOption.variants == 2 * .profiles.temporalStringOption.files
  and .profiles.typedSetGate.files >= 22 and .profiles.typedSetGate.variants == 2 * .profiles.typedSetGate.files
  and .profiles.newCapture.files >= 4 and .profiles.newCapture.variants == 2 * .profiles.newCapture.files
  and .profiles.newCaptureRealm.files >= 1 and .profiles.newCaptureRealm.variants == 2 * .profiles.newCaptureRealm.files
  and .profiles.entryFailure.files >= 9 and .profiles.entryFailure.variants == 2 * .profiles.entryFailure.files
  and .profiles.callActual.files >= 4 and .profiles.callActual.variants == 2 * .profiles.callActual.files
  and .profiles.typedSetDetach.files >= 8 and .profiles.typedSetDetach.variants == 2 * .profiles.typedSetDetach.files
  and .profiles.callOrderSloppy.files >= 2 and .profiles.callOrderSloppy.variants == .profiles.callOrderSloppy.files
  and .profiles.callOrder.files >= 3 and .profiles.callOrder.variants == 2 * .profiles.callOrder.files
  and .profiles.typedSetEffects.files >= 10 and .profiles.typedSetEffects.variants == 2 * .profiles.typedSetEffects.files
  and .profiles.typedSetLate.files >= 1 and .profiles.typedSetLate.variants == 2 * .profiles.typedSetLate.files
  and .profiles.entryArray.files >= 9 and .profiles.entryArray.variants == 2 * .profiles.entryArray.files
  and .profiles.entryArrayHelper.files >= 1 and .profiles.entryArrayHelper.variants == 2 * .profiles.entryArrayHelper.files
  and .profiles.entryArrayCompare.files >= 1 and .profiles.entryArrayCompare.variants == 2 * .profiles.entryArrayCompare.files
  and .profiles.evalArguments.files >= 6 and .profiles.evalArguments.variants == 2 * .profiles.evalArguments.files
  and .profiles.typedSetPayload.files >= 1 and .profiles.typedSetPayload.variants == 2 * .profiles.typedSetPayload.files
  and .profiles.evalInheritedSloppy.files >= 1 and .profiles.evalInheritedSloppy.variants == .profiles.evalInheritedSloppy.files
  and .profiles.evalInheritedStrict.files >= 1 and .profiles.evalInheritedStrict.variants == .profiles.evalInheritedStrict.files
  and .profiles.entrySequence.files >= 1 and .profiles.entrySequence.variants == 2 * .profiles.entrySequence.files
  and .profiles.entrySequenceCompare.files >= 1 and .profiles.entrySequenceCompare.variants == 2 * .profiles.entrySequenceCompare.files
  and .profiles.evalForeignSloppy.files >= 1 and .profiles.evalForeignSloppy.variants == .profiles.evalForeignSloppy.files
  and .profiles.typedSetTables.files >= 12 and .profiles.typedSetTables.variants == 2 * .profiles.typedSetTables.files
  and .profiles.callCapture.files >= 4 and .profiles.callCapture.variants == 2 * .profiles.callCapture.files
  and .profiles.prototypeChange.files >= 16 and .profiles.prototypeChange.variants == 2 * .profiles.prototypeChange.files
  and .profiles.prototypeAccessor.files >= 9 and .profiles.prototypeAccessor.variants == 2 * .profiles.prototypeAccessor.files
  and .profiles.callBaseSloppy.files >= 1 and .profiles.callBaseSloppy.variants == .profiles.callBaseSloppy.files
  and .profiles.typedSetSlots.files >= 10 and .profiles.typedSetSlots.variants == 2 * .profiles.typedSetSlots.files
  and .profiles.prototypeBoundary.files >= 2 and .profiles.prototypeBoundary.variants == 2 * .profiles.prototypeBoundary.files
  and .profiles.prototypeBoundaryLegacy.files >= 3 and .profiles.prototypeBoundaryLegacy.variants == 2 * .profiles.prototypeBoundaryLegacy.files
  and .profiles.prototypeAttributes.files >= 3 and .profiles.prototypeAttributes.variants == 2 * .profiles.prototypeAttributes.files
  and .profiles.typedSetPrimitive.files >= 2 and .profiles.typedSetPrimitive.variants == 2 * .profiles.typedSetPrimitive.files
  and .profiles.boundNewTarget.files >= 4 and .profiles.boundNewTarget.variants == 2 * .profiles.boundNewTarget.files
  and .profiles.typedSetBigInt.files >= 7 and .profiles.typedSetBigInt.variants == 2 * .profiles.typedSetBigInt.files
  and .profiles.typedSetWidth.files >= 2 and .profiles.typedSetWidth.variants == 2 * .profiles.typedSetWidth.files
  and .profiles.referencePrimitiveRealm.files >= 2 and .profiles.referencePrimitiveRealm.variants == 2 * .profiles.referencePrimitiveRealm.files
  and .profiles.referencePrimitive.files >= 2 and .profiles.referencePrimitive.variants == 2 * .profiles.referencePrimitive.files
  and .profiles.typedSetContent.files >= 3 and .profiles.typedSetContent.variants == 2 * .profiles.typedSetContent.files
  and .profiles.referenceMissing.files >= 2 and .profiles.referenceMissing.variants == 2 * .profiles.referenceMissing.files
  and .profiles.referenceMissingStrict.files >= 3 and .profiles.referenceMissingStrict.variants == .profiles.referenceMissingStrict.files
  and .profiles.boundMetadata.files >= 5 and .profiles.boundMetadata.variants == 2 * .profiles.boundMetadata.files
  and .profiles.boundMetadataHelper.files >= 4 and .profiles.boundMetadataHelper.variants == 2 * .profiles.boundMetadataHelper.files
  and .profiles.referenceDelete.files >= 1 and .profiles.referenceDelete.variants == 2 * .profiles.referenceDelete.files
  and .profiles.referenceDeleteSloppy.files >= 3 and .profiles.referenceDeleteSloppy.variants == .profiles.referenceDeleteSloppy.files
  and .profiles.typedRange.files >= 28 and .profiles.typedRange.variants == 2 * .profiles.typedRange.files
  and .profiles.typedRangeGate.files >= 24 and .profiles.typedRangeGate.variants == 2 * .profiles.typedRangeGate.files
  and .profiles.referenceUpdate.files >= 7 and .profiles.referenceUpdate.variants == 2 * .profiles.referenceUpdate.files
  and .profiles.reflectAbrupt.files >= 31 and .profiles.reflectAbrupt.variants == 2 * .profiles.reflectAbrupt.files
  and .profiles.typedRangeFill.files >= 10 and .profiles.typedRangeFill.variants == 2 * .profiles.typedRangeFill.files
  and .profiles.referenceVoid.files >= 8 and .profiles.referenceVoid.variants == 2 * .profiles.referenceVoid.files
  and .profiles.referenceVoidSloppy.files >= 1 and .profiles.referenceVoidSloppy.variants == .profiles.referenceVoidSloppy.files
  and .profiles.typedRangeDetach.files >= 6 and .profiles.typedRangeDetach.variants == 2 * .profiles.typedRangeDetach.files
  and .profiles.reflectData.files >= 18 and .profiles.reflectData.variants == 2 * .profiles.reflectData.files
  and .profiles.reflectDataCompare.files >= 3 and .profiles.reflectDataCompare.variants == 2 * .profiles.reflectDataCompare.files
  and .profiles.reflectDataHelper.files >= 1 and .profiles.reflectDataHelper.variants == 2 * .profiles.reflectDataHelper.files
  and .profiles.referenceFields.files >= 8 and .profiles.referenceFields.variants == 2 * .profiles.referenceFields.files
  and .profiles.typedRangeReturn.files >= 10 and .profiles.typedRangeReturn.variants == 2 * .profiles.typedRangeReturn.files
  and .profiles.reflectSetter.files >= 3 and .profiles.reflectSetter.variants == 2 * .profiles.reflectSetter.files
  and .profiles.referenceLineage.files >= 5 and .profiles.referenceLineage.variants == 2 * .profiles.referenceLineage.files
  and .profiles.reflectExtensible.files >= 3 and .profiles.reflectExtensible.variants == 2 * .profiles.reflectExtensible.files
  and .profiles.referenceCounter.files >= 5 and .profiles.referenceCounter.variants == 2 * .profiles.referenceCounter.files
  and .profiles.typedWindow.files >= 16 and .profiles.typedWindow.variants == 2 * .profiles.typedWindow.files
  and .profiles.reflectConstruct.files >= 1 and .profiles.reflectConstruct.variants == 2 * .profiles.reflectConstruct.files
  and .profiles.typedWindowGate.files >= 16 and .profiles.typedWindowGate.variants == 2 * .profiles.typedWindowGate.files
  and .profiles.objectIdentity.files >= 9 and .profiles.objectIdentity.variants == 2 * .profiles.objectIdentity.files
  and .profiles.typedWindowSizes.files >= 8 and .profiles.typedWindowSizes.variants == 2 * .profiles.typedWindowSizes.files
  and .profiles.referenceAliases.files >= 3 and .profiles.referenceAliases.variants == 2 * .profiles.referenceAliases.files
  and .profiles.dynamicFormals.files >= 14 and .profiles.dynamicFormals.variants >= 19
  and .profiles.descriptorSnapshotHelper.files >= 9 and .profiles.descriptorSnapshotHelper.variants == 2 * .profiles.descriptorSnapshotHelper.files
  and .profiles.typedJoin.files >= 10 and .profiles.typedJoin.variants == 2 * .profiles.typedJoin.files
  and .profiles.accessorBuiltin.files >= 5 and .profiles.accessorBuiltin.variants == 2 * .profiles.accessorBuiltin.files
  and .profiles.typedWindowDiff.files >= 4 and .profiles.typedWindowDiff.variants == 2 * .profiles.typedWindowDiff.files
  and .profiles.typedInternal.files >= 4 and .profiles.typedInternal.variants == 2 * .profiles.typedInternal.files
  and .profiles.typedJoinDetach.files >= 2 and .profiles.typedJoinDetach.variants == 2 * .profiles.typedJoinDetach.files
  and .profiles.descriptorCallbacks.files >= 9 and .profiles.descriptorCallbacks.variants == 2 * .profiles.descriptorCallbacks.files
  and .profiles.numericGlobals.files >= 15 and .profiles.numericGlobals.variants == 2 * .profiles.numericGlobals.files
  and .profiles.numericBindingProperty.files >= 4 and .profiles.numericBindingProperty.variants == 2 * .profiles.numericBindingProperty.files
  and .profiles.numericBinding.files >= 9 and .profiles.numericBinding.variants == 2 * .profiles.numericBinding.files
  and .profiles.numericInputNaN.files >= 1 and .profiles.numericInputNaN.variants == 2 * .profiles.numericInputNaN.files
  and .profiles.numericInput.files >= 3 and .profiles.numericInput.variants == 2 * .profiles.numericInput.files
  and .profiles.numericPrefix.files >= 51 and .profiles.numericPrefix.variants == 2 * .profiles.numericPrefix.files
  and .profiles.numericGuards.files >= 20 and .profiles.numericGuards.variants == 2 * .profiles.numericGuards.files
  and .profiles.numericWrappers.files >= 11 and .profiles.numericWrappers.variants == 2 * .profiles.numericWrappers.files
  and .profiles.numericHooks.files >= 3 and .profiles.numericHooks.variants == 2 * .profiles.numericHooks.files
  and .profiles.numericSpaces.files >= 5 and .profiles.numericSpaces.variants == 2 * .profiles.numericSpaces.files
  and .profiles.numericUnits.files >= 1 and .profiles.numericUnits.variants == 2 * .profiles.numericUnits.files
  and .profiles.uriReject.files >= 46 and .profiles.uriReject.variants == 2 * .profiles.uriReject.files
  and .profiles.uriHex.files >= 16 and .profiles.uriHex.variants == 2 * .profiles.uriHex.files
  and .profiles.uriBindingProperty.files >= 4 and .profiles.uriBindingProperty.variants == 2 * .profiles.uriBindingProperty.files
  and .profiles.uriBinding.files >= 24 and .profiles.uriBinding.variants == 2 * .profiles.uriBinding.files
  and .profiles.uriLiteral.files >= 27 and .profiles.uriLiteral.variants == 2 * .profiles.uriLiteral.files
  and .profiles.uriSurrogates.files >= 10 and .profiles.uriSurrogates.variants == 2 * .profiles.uriSurrogates.files
  and .profiles.uriUnitsRaw.files >= 2 and .profiles.uriUnitsRaw.variants == 2 * .profiles.uriUnitsRaw.files
  and .profiles.uriUnits.files >= 8 and .profiles.uriUnits.variants == 2 * .profiles.uriUnits.files
  and .profiles.uriHooks.files >= 4 and .profiles.uriHooks.variants == 2 * .profiles.uriHooks.files
  and .profiles.uriAscii.files >= 4 and .profiles.uriAscii.variants == 2 * .profiles.uriAscii.files
  and .profiles.uriOctets.files >= 6 and .profiles.uriOctets.variants == 2 * .profiles.uriOctets.files
  and .profiles.uriWrite.files >= 10 and .profiles.uriWrite.variants == 2 * .profiles.uriWrite.files
  and .profiles.accessorCatalogue.files >= 9 and .profiles.accessorCatalogue.variants == 2 * .profiles.accessorCatalogue.files
  and .profiles.typedJoinGrowth.files >= 2 and .profiles.typedJoinGrowth.variants == 2 * .profiles.typedJoinGrowth.files
  and .profiles.typedJoinOnce.files >= 1 and .profiles.typedJoinOnce.variants == 2 * .profiles.typedJoinOnce.files
  and .profiles.boundIntrinsic.files >= 6 and .profiles.boundIntrinsic.variants == 2 * .profiles.boundIntrinsic.files
  and .profiles.boundDispatch.files >= 4 and .profiles.boundDispatch.variants == 2 * .profiles.boundDispatch.files
  and .profiles.objectAttributesSloppy.files >= 2 and .profiles.objectAttributesSloppy.variants == .profiles.objectAttributesSloppy.files
  and .profiles.objectAttributes.files >= 2 and .profiles.objectAttributes.variants == 2 * .profiles.objectAttributes.files
  and .profiles.typedInput.files >= 10 and .profiles.typedInput.variants == 2 * .profiles.typedInput.files
  and .profiles.typedInputCells.files >= 6 and .profiles.typedInputCells.variants == 2 * .profiles.typedInputCells.files
  and .profiles.prototypeGlobals.files >= 18 and .profiles.prototypeGlobals.variants == 2 * .profiles.prototypeGlobals.files
  and .profiles.prototypeGuards.files >= 2 and .profiles.prototypeGuards.variants == 2 * .profiles.prototypeGuards.files
  and .profiles.prototypeGuardsHelper.files >= 6 and .profiles.prototypeGuardsHelper.variants == 2 * .profiles.prototypeGuardsHelper.files
  and .profiles.typedInputHooks.files >= 10 and .profiles.typedInputHooks.variants == 2 * .profiles.typedInputHooks.files
  and .profiles.operatorTypeof.files >= 8 and .profiles.operatorTypeof.variants == 2 * .profiles.operatorTypeof.files
  and .profiles.operatorTypeofFunction.files >= 1 and .profiles.operatorTypeofFunction.variants == 2 * .profiles.operatorTypeofFunction.files
  and .profiles.evalSpacing.files >= 2 and .profiles.evalSpacing.variants == 2 * .profiles.evalSpacing.files
  and .profiles.typedInputBig.files >= 7 and .profiles.typedInputBig.variants == 2 * .profiles.typedInputBig.files
  and .profiles.typedInputWidth.files >= 2 and .profiles.typedInputWidth.variants == 2 * .profiles.typedInputWidth.files
  and .profiles.throwerIntrinsic.files >= 13 and .profiles.throwerIntrinsic.variants == 2 * .profiles.throwerIntrinsic.files
  and .profiles.throwerIntrinsicHelper.files >= 2 and .profiles.throwerIntrinsicHelper.variants == 2 * .profiles.throwerIntrinsicHelper.files
  and .profiles.stringUnits.files >= 20 and .profiles.stringUnits.variants == 2 * .profiles.stringUnits.files
  and .profiles.typedLocale.files >= 14 and .profiles.typedLocale.variants == 2 * .profiles.typedLocale.files
  and .profiles.throwerRealm.files >= 1 and .profiles.throwerRealm.variants == 2 * .profiles.throwerRealm.files
  and .profiles.stringLegacySloppy.files >= 3 and .profiles.stringLegacySloppy.variants == .profiles.stringLegacySloppy.files
  and .profiles.stringLineEval.files >= 5 and .profiles.stringLineEval.variants == 2 * .profiles.stringLineEval.files
  and .profiles.globalConstructor.files >= 17 and .profiles.globalConstructor.variants == 2 * .profiles.globalConstructor.files
  and .profiles.globalDynamicConstructor.files >= 1 and .profiles.globalDynamicConstructor.variants == 2 * .profiles.globalDynamicConstructor.files
  and .profiles.typedLocaleFormat.files >= 4 and .profiles.typedLocaleFormat.variants == 2 * .profiles.typedLocaleFormat.files
  and .profiles.typedLocaleTag.files >= 4 and .profiles.typedLocaleTag.variants == 2 * .profiles.typedLocaleTag.files
  and .profiles.typedLocaleCapture.files >= 2 and .profiles.typedLocaleCapture.variants == 2 * .profiles.typedLocaleCapture.files
  and .profiles.stringPair.files >= 8 and .profiles.stringPair.variants == 2 * .profiles.stringPair.files
  and .profiles.accessorSurface.files >= 33 and .profiles.accessorSurface.variants == 2 * .profiles.accessorSurface.files
  and .profiles.typedIterCore.files >= 10 and .profiles.typedIterCore.variants == 2 * .profiles.typedIterCore.files
  and .profiles.typedIterPair.files >= 2 and .profiles.typedIterPair.variants == 2 * .profiles.typedIterPair.files
  and .profiles.equalityHook.files >= 6 and .profiles.equalityHook.variants == 2 * .profiles.equalityHook.files
  and .profiles.numberSurface.files >= 13 and .profiles.numberSurface.variants == 2 * .profiles.numberSurface.files
  and .profiles.numberSurfaceHelper.files >= 14 and .profiles.numberSurfaceHelper.variants == 2 * .profiles.numberSurfaceHelper.files
  and .profiles.typedGetter.files >= 15 and .profiles.typedGetter.variants == 2 * .profiles.typedGetter.files
  and .profiles.numberRange.files >= 1 and .profiles.numberRange.variants == 2 * .profiles.numberRange.files
  and .profiles.numberRangeHelper.files >= 1 and .profiles.numberRangeHelper.variants == 2 * .profiles.numberRangeHelper.files
  and .profiles.wrapperInheritance.files >= 20 and .profiles.wrapperInheritance.variants == 2 * .profiles.wrapperInheritance.files
  and .profiles.equalityIdentity.files >= 6 and .profiles.equalityIdentity.variants == 2 * .profiles.equalityIdentity.files
  and .profiles.typedOwnKeys.files >= 8 and .profiles.typedOwnKeys.variants == 2 * .profiles.typedOwnKeys.files
  and .profiles.typedOwnResize.files >= 4 and .profiles.typedOwnResize.variants == 2 * .profiles.typedOwnResize.files
  and .profiles.wrapperBindings.files >= 4 and .profiles.wrapperBindings.variants == 2 * .profiles.wrapperBindings.files
  and .profiles.wrapperTag.files >= 8 and .profiles.wrapperTag.variants == 2 * .profiles.wrapperTag.files
  and .profiles.equalityThrow.files >= 4 and .profiles.equalityThrow.variants == 2 * .profiles.equalityThrow.files
  and .profiles.equalityEval.files >= 4 and .profiles.equalityEval.variants == 2 * .profiles.equalityEval.files
  and .profiles.listActuals.files >= 3 and .profiles.listActuals.variants == 2 * .profiles.listActuals.files
  and .profiles.preventAbrupt.files >= 6 and .profiles.preventAbrupt.variants == 2 * .profiles.preventAbrupt.files
  and .profiles.proxyKeyOrder.files >= 6 and .profiles.proxyKeyOrder.variants == 2 * .profiles.proxyKeyOrder.files
  and .profiles.numberGlobals.files >= 2 and .profiles.numberGlobals.variants == 2 * .profiles.numberGlobals.files
  and .profiles.numberGlobalsSloppy.files >= 3 and .profiles.numberGlobalsSloppy.variants == .profiles.numberGlobalsSloppy.files
  and .profiles.typedHas.files >= 4 and .profiles.typedHas.variants == 2 * .profiles.typedHas.files
  and .profiles.typedOwnDetach.files >= 2 and .profiles.typedOwnDetach.variants == 2 * .profiles.typedOwnDetach.files
  and .profiles.typedOwnInfinity.files >= 2 and .profiles.typedOwnInfinity.variants == .profiles.typedOwnInfinity.files
  and .profiles.gradualUnderflow.files >= 1 and .profiles.gradualUnderflow.variants == 2 * .profiles.gradualUnderflow.files
  and .profiles.integrityPatch.files >= 2 and .profiles.integrityPatch.variants == 2 * .profiles.integrityPatch.files
  and .profiles.dynamicMetadata.files >= 4 and .profiles.dynamicMetadata.variants == 2 * .profiles.dynamicMetadata.files
  and .profiles.dynamicMetadataHelper.files >= 1 and .profiles.dynamicMetadataHelper.variants == 2 * .profiles.dynamicMetadataHelper.files
  and .profiles.typedDefineOrdinary.files >= 6 and .profiles.typedDefineOrdinary.variants == 2 * .profiles.typedDefineOrdinary.files
  and .profiles.typedDefineNumeric.files >= 2 and .profiles.typedDefineNumeric.variants == 2 * .profiles.typedDefineNumeric.files
  and .profiles.typedDefineClosed.files >= 4 and .profiles.typedDefineClosed.variants == 2 * .profiles.typedDefineClosed.files
  and .profiles.annexBarrier.files >= 112 and .profiles.annexBarrier.variants == .profiles.annexBarrier.files
  and .profiles.dynamicLookup.files >= 6 and .profiles.dynamicLookup.variants == 2 * .profiles.dynamicLookup.files
  and .profiles.dynamicConstruction.files >= 4 and .profiles.dynamicConstruction.variants == 2 * .profiles.dynamicConstruction.files
  and .profiles.typedRelative.files >= 8 and .profiles.typedRelative.variants == 2 * .profiles.typedRelative.files
  and .profiles.annexScript.files >= 88 and .profiles.annexScript.variants == .profiles.annexScript.files
  and .profiles.annexParameter.files >= 40 and .profiles.annexParameter.variants == .profiles.annexParameter.files
  and .profiles.enumerationIntrinsic.files >= 6 and .profiles.enumerationIntrinsic.variants == 2 * .profiles.enumerationIntrinsic.files
  and .profiles.enumerationIntrinsicDynamic.files >= 2 and .profiles.enumerationIntrinsicDynamic.variants == 2 * .profiles.enumerationIntrinsicDynamic.files
  and .profiles.iteratorSurface.files >= 39 and .profiles.iteratorSurface.variants == 2 * .profiles.iteratorSurface.files
  and .profiles.annexCapture.files >= 16 and .profiles.annexCapture.variants == .profiles.annexCapture.files
  and .profiles.typedWithValues.files >= 3 and .profiles.typedWithValues.variants == 2 * .profiles.typedWithValues.files
  and .profiles.typedWithCalls.files >= 3 and .profiles.typedWithCalls.variants == 2 * .profiles.typedWithCalls.files
  and .profiles.typedWithEdit.files >= 2 and .profiles.typedWithEdit.variants == 2 * .profiles.typedWithEdit.files
  and .profiles.annexGlobal.files >= 16 and .profiles.annexGlobal.variants == .profiles.annexGlobal.files
  and .profiles.iteratorInputs.files >= 16 and .profiles.iteratorInputs.variants == 2 * .profiles.iteratorInputs.files
  and .profiles.typedWithResize.files >= 1 and .profiles.typedWithResize.variants == 2 * .profiles.typedWithResize.files
  and .profiles.typedWithExtend.files >= 1 and .profiles.typedWithExtend.variants == 2 * .profiles.typedWithExtend.files
  and .profiles.typedWithShrink.files >= 2 and .profiles.typedWithShrink.variants == 2 * .profiles.typedWithShrink.files
  and .profiles.typedWithDraftShrink.files >= 2 and .profiles.typedWithDraftShrink.variants == 2 * .profiles.typedWithDraftShrink.files
  and .profiles.iteratorClosure.files >= 11 and .profiles.iteratorClosure.variants == 2 * .profiles.iteratorClosure.files
  and .profiles.annexLocal.files >= 4 and .profiles.annexLocal.variants == .profiles.annexLocal.files
  and .profiles.annexCollision.files >= 1 and .profiles.annexCollision.variants == .profiles.annexCollision.files
  and .profiles.iteratorProxyValue.files >= 6 and .profiles.iteratorProxyValue.variants == 2 * .profiles.iteratorProxyValue.files
  and .profiles.thisForward.files >= 30 and .profiles.thisForward.variants == 2 * .profiles.thisForward.files
  and .profiles.thisForwardSloppy.files >= 34 and .profiles.thisForwardSloppy.variants == .profiles.thisForwardSloppy.files
  and .profiles.iteratorEager.files >= 11 and .profiles.iteratorEager.variants == 2 * .profiles.iteratorEager.files
  and .profiles.thisNestSloppy.files >= 42 and .profiles.thisNestSloppy.variants == .profiles.thisNestSloppy.files
  and .profiles.thisNestStrict.files >= 24 and .profiles.thisNestStrict.variants == .profiles.thisNestStrict.files
  and .profiles.iteratorAdapt.files >= 5 and .profiles.iteratorAdapt.variants == 2 * .profiles.iteratorAdapt.files
  and .profiles.typedChange.files >= 3 and .profiles.typedChange.variants == 2 * .profiles.typedChange.files
  and .profiles.typedChangeKind.files >= 3 and .profiles.typedChangeKind.variants == 2 * .profiles.typedChangeKind.files
  and .profiles.iteratorLive.files >= 5 and .profiles.iteratorLive.variants == 2 * .profiles.iteratorLive.files
  and .profiles.typedChangeLength.files >= 3 and .profiles.typedChangeLength.variants == 2 * .profiles.typedChangeLength.files
  and .profiles.iteratorPass.files >= 2 and .profiles.iteratorPass.variants == 2 * .profiles.iteratorPass.files
  and .profiles.thisAccessor.files >= 16 and .profiles.thisAccessor.variants == 2 * .profiles.thisAccessor.files
  and .profiles.thisAccessorStrict.files >= 2 and .profiles.thisAccessorStrict.variants == .profiles.thisAccessorStrict.files
  and .profiles.thisAccessorSloppy.files >= 2 and .profiles.thisAccessorSloppy.variants == .profiles.thisAccessorSloppy.files
  and .profiles.typedSort.files >= 3 and .profiles.typedSort.variants == 2 * .profiles.typedSort.files
  and .profiles.typedSortExplicit.files >= 2 and .profiles.typedSortExplicit.variants == 2 * .profiles.typedSortExplicit.files
  and .profiles.typedSortValues.files >= 2 and .profiles.typedSortValues.variants == 2 * .profiles.typedSortValues.files
  and .profiles.thisCreatedSloppy.files >= 10 and .profiles.thisCreatedSloppy.variants == .profiles.thisCreatedSloppy.files
  and .profiles.thisCreatedStrict.files >= 6 and .profiles.thisCreatedStrict.variants == .profiles.thisCreatedStrict.files
  and .profiles.thisCreated.files >= 1 and .profiles.thisCreated.variants == 2 * .profiles.thisCreated.files
  and .profiles.iteratorConsumer.files >= 2 and .profiles.iteratorConsumer.variants == 2 * .profiles.iteratorConsumer.files
  and .profiles.typedAnswer.files >= 22 and .profiles.typedAnswer.variants == 2 * .profiles.typedAnswer.files
  and .profiles.thisDynamicStrict.files >= 8 and .profiles.thisDynamicStrict.variants == .profiles.thisDynamicStrict.files
  and .profiles.thisDynamicSloppy.files >= 13 and .profiles.thisDynamicSloppy.variants == .profiles.thisDynamicSloppy.files
  and .profiles.thisDynamic.files >= 6 and .profiles.thisDynamic.variants == 2 * .profiles.thisDynamic.files
  and .profiles.iteratorLazy.files >= 4 and .profiles.iteratorLazy.variants == 2 * .profiles.iteratorLazy.files
  and .profiles.typedAnswerAny.files >= 4 and .profiles.typedAnswerAny.variants == 2 * .profiles.typedAnswerAny.files
  and .profiles.thisReplace.files >= 4 and .profiles.thisReplace.variants == 2 * .profiles.thisReplace.files
  and .profiles.thisReplaceSloppy.files >= 2 and .profiles.thisReplaceSloppy.variants == .profiles.thisReplaceSloppy.files
  and .profiles.iteratorRelease.files >= 6 and .profiles.iteratorRelease.variants == 2 * .profiles.iteratorRelease.files
  and .profiles.typedAnswerBool.files >= 8 and .profiles.typedAnswerBool.variants == 2 * .profiles.typedAnswerBool.files
  and .profiles.callActivationSloppy.files >= 4 and .profiles.callActivationSloppy.variants == .profiles.callActivationSloppy.files
  and .profiles.callActivation.files >= 7 and .profiles.callActivation.variants == 2 * .profiles.callActivation.files
  and .profiles.callActivationStrict.files >= 1 and .profiles.callActivationStrict.variants == .profiles.callActivationStrict.files
  and .profiles.iteratorBinding.files >= 3 and .profiles.iteratorBinding.variants == 2 * .profiles.iteratorBinding.files
  and .profiles.activationScopeStrict.files >= 3 and .profiles.activationScopeStrict.variants == .profiles.activationScopeStrict.files
  and .profiles.activationScopeSloppy.files >= 2 and .profiles.activationScopeSloppy.variants == .profiles.activationScopeSloppy.files
  and .profiles.iteratorLimits.files >= 2 and .profiles.iteratorLimits.variants == 2 * .profiles.iteratorLimits.files
  and .profiles.typedTransform.files >= 12 and .profiles.typedTransform.variants == 2 * .profiles.typedTransform.files
  and .profiles.typedTransformCompare.files >= 4 and .profiles.typedTransformCompare.variants == 2 * .profiles.typedTransformCompare.files
  and .profiles.typedFilterOrder.files >= 4 and .profiles.typedFilterOrder.variants == 2 * .profiles.typedFilterOrder.files
  and .profiles.iteratorTrap.files >= 5 and .profiles.iteratorTrap.variants == 2 * .profiles.iteratorTrap.files
  and .profiles.atomicAccessBoth.files >= 18 and .profiles.atomicAccessBoth.variants == 2 * .profiles.atomicAccessBoth.files
  and .profiles.atomicAccessHelpers.files >= 16 and .profiles.atomicAccessHelpers.variants == 2 * .profiles.atomicAccessHelpers.files
  and .profiles.atomicAccessTyped.files >= 25 and .profiles.atomicAccessTyped.variants == 2 * .profiles.atomicAccessTyped.files
  and .profiles.atomicAccess.files >= 1 and .profiles.atomicAccess.variants == 2 * .profiles.atomicAccess.files
  and .profiles.iteratorProxyCounter.files >= 6 and .profiles.iteratorProxyCounter.variants == 2 * .profiles.iteratorProxyCounter.files
  and .profiles.typedFilterDetach.files >= 2 and .profiles.typedFilterDetach.variants == 2 * .profiles.typedFilterDetach.files
  and .profiles.typedFilterDraftDetach.files >= 1 and .profiles.typedFilterDraftDetach.variants == 2 * .profiles.typedFilterDraftDetach.files
  and .profiles.typedFilterDraftShrink.files >= 1 and .profiles.typedFilterDraftShrink.variants == 2 * .profiles.typedFilterDraftShrink.files
  and .profiles.atomicCellTyped.files >= 18 and .profiles.atomicCellTyped.variants == 2 * .profiles.atomicCellTyped.files
  and .profiles.atomicCell.files >= 10 and .profiles.atomicCell.variants == 2 * .profiles.atomicCell.files
  and .profiles.iteratorRelay.files >= 2 and .profiles.iteratorRelay.variants == 2 * .profiles.iteratorRelay.files
  and .profiles.iteratorRelayNested.files >= 1 and .profiles.iteratorRelayNested.variants == 2 * .profiles.iteratorRelayNested.files
  and .profiles.iteratorInnerThrow.files >= 3 and .profiles.iteratorInnerThrow.variants == 2 * .profiles.iteratorInnerThrow.files
  and .profiles.atomicReject.files >= 9 and .profiles.atomicReject.variants == 2 * .profiles.atomicReject.files
  and .profiles.typedReverse.files >= 2 and .profiles.typedReverse.variants == 2 * .profiles.typedReverse.files
  and .profiles.typedReverseViews.files >= 2 and .profiles.typedReverseViews.variants == 2 * .profiles.typedReverseViews.files
  and .profiles.iteratorRealmError.files >= 5 and .profiles.iteratorRealmError.variants == 2 * .profiles.iteratorRealmError.files
  and .profiles.typedReverseLength.files >= 2 and .profiles.typedReverseLength.variants == 2 * .profiles.typedReverseLength.files
  and .profiles.typedSortLength.files >= 2 and .profiles.typedSortLength.variants == 2 * .profiles.typedSortLength.files
  and .profiles.iteratorRealmResult.files >= 2 and .profiles.iteratorRealmResult.variants == 2 * .profiles.iteratorRealmResult.files
  and .profiles.typedReverseProps.files >= 2 and .profiles.typedReverseProps.variants == 2 * .profiles.typedReverseProps.files
  and .profiles.typedSortPrimitive.files >= 2 and .profiles.typedSortPrimitive.variants == 2 * .profiles.typedSortPrimitive.files
  and .profiles.iteratorArrayResult.files >= 2 and .profiles.iteratorArrayResult.variants == 2 * .profiles.iteratorArrayResult.files
  and .profiles.atomicPermit.files >= 2 and .profiles.atomicPermit.variants == 2 * .profiles.atomicPermit.files
  and .profiles.bufferSlots.files >= 44 and .profiles.bufferSlots.variants == 2 * .profiles.bufferSlots.files
  and .profiles.bufferSlotsDetach.files >= 5 and .profiles.bufferSlotsDetach.variants == 2 * .profiles.bufferSlotsDetach.files
  and .profiles.bufferMove.files >= 24 and .profiles.bufferMove.variants == 2 * .profiles.bufferMove.files
  and .profiles.bufferAttempt.files >= 28 and .profiles.bufferAttempt.variants == 2 * .profiles.bufferAttempt.files
  and .profiles.bufferAttemptDetach.files >= 4 and .profiles.bufferAttemptDetach.variants == 2 * .profiles.bufferAttemptDetach.files
  and .profiles.bufferResize.files >= 7 and .profiles.bufferResize.variants == 2 * .profiles.bufferResize.files
  and .profiles.bufferUnbound.files >= 3 and .profiles.bufferUnbound.variants == 2 * .profiles.bufferUnbound.files
  and .profiles.bufferSpecies.files >= 22 and .profiles.bufferSpecies.variants == 2 * .profiles.bufferSpecies.files
  and ([.differences.proofs[] | select(.profile == "bufferSlice")] as $empty
    | ($empty | length) == 1 and $empty[0].path == "test/built-ins/SharedArrayBuffer/prototype/slice/zero-length-buffer.js"
      and $empty[0].sha256 == "cfbb8c1766ee7b87a53e5b9d072d540d591d874fe7d5e614409519f3169c4dbc")
  and .profiles.bufferSlice.files >= 33 and .profiles.bufferSlice.variants == 2 * .profiles.bufferSlice.files
  and .profiles.bufferView.files >= 8 and .profiles.bufferView.variants == 2 * .profiles.bufferView.files
  and .profiles.bufferViewTyped.files >= 5 and .profiles.bufferViewTyped.variants == 2 * .profiles.bufferViewTyped.files
  and .profiles.bufferBuild.files >= 30 and .profiles.bufferBuild.variants == 2 * .profiles.bufferBuild.files
  and .profiles.bufferTarget.files >= 8 and .profiles.bufferTarget.variants == 2 * .profiles.bufferTarget.files
  and .profiles.bufferTargetEmpty.files >= 2 and .profiles.bufferTargetEmpty.variants == 2 * .profiles.bufferTargetEmpty.files
  and .profiles.bufferIndex.files >= 2 and .profiles.bufferIndex.variants == 2 * .profiles.bufferIndex.files
  and .profiles.uint8Hex.files >= 5 and .profiles.uint8Hex.variants == 2 * .profiles.uint8Hex.files
  and .profiles.uint8HexArray.files >= 5 and .profiles.uint8HexArray.variants == 2 * .profiles.uint8HexArray.files
  and .profiles.uint8Guard.files >= 4 and .profiles.uint8Guard.variants == 2 * .profiles.uint8Guard.files
  and .profiles.uint8GuardConstructor.files >= 6 and .profiles.uint8GuardConstructor.variants == 2 * .profiles.uint8GuardConstructor.files
  and .profiles.uint8GuardDetach.files >= 4 and .profiles.uint8GuardDetach.variants == 2 * .profiles.uint8GuardDetach.files
  and .profiles.uint8Brand.files >= 2 and .profiles.uint8Brand.variants == 2 * .profiles.uint8Brand.files
  and .profiles.uint8Encode.files >= 4 and .profiles.uint8Encode.variants == 2 * .profiles.uint8Encode.files
  and .profiles.uint8Decode.files >= 2 and .profiles.uint8Decode.variants == 2 * .profiles.uint8Decode.files
  and .profiles.uint8DecodeArray.files >= 12 and .profiles.uint8DecodeArray.variants == 2 * .profiles.uint8DecodeArray.files
  and .profiles.uint8Options.files >= 2 and .profiles.uint8Options.variants == 2 * .profiles.uint8Options.files
  and .profiles.uint8Factory.files >= 2 and .profiles.uint8Factory.variants == 2 * .profiles.uint8Factory.files
  and ([.differences.proofs[] | select(.profile == "uint8Limit")] as $full
    | ($full | length) == 1 and $full[0].path == "test/built-ins/Uint8Array/prototype/setFromBase64/trailing-garbage.js"
      and $full[0].sha256 == "a71b45ce1744bcc73f624aee88c8a5ca4b2948cb0dabc71c1286b0ab5bbf219e")
  and .profiles.uint8Limit.files >= 1 and .profiles.uint8Limit.variants == 2 * .profiles.uint8Limit.files
  and .profiles.bufferMeta.files >= 1 and .profiles.bufferMeta.variants == 2 * .profiles.bufferMeta.files
  and .profiles.bufferMetaProperties.files >= 2 and .profiles.bufferMetaProperties.variants == 2 * .profiles.bufferMetaProperties.files
  and .profiles.atomicWaitGate.files >= 35 and .profiles.atomicWaitGate.variants == 2 * .profiles.atomicWaitGate.files
  and .profiles.iteratorCrossBrand.files >= 2 and .profiles.iteratorCrossBrand.variants == 2 * .profiles.iteratorCrossBrand.files
  and .profiles.iteratorMethodView.files >= 1 and .profiles.iteratorMethodView.variants == 2 * .profiles.iteratorMethodView.files
  and .profiles.atomicWaitReceiver.files >= 17 and .profiles.atomicWaitReceiver.variants == 2 * .profiles.atomicWaitReceiver.files
  and .profiles.atomicWaitReceiverDetach.files >= 6 and .profiles.atomicWaitReceiverDetach.variants == 2 * .profiles.atomicWaitReceiverDetach.files
  and .profiles.iteratorProxyMap.files >= 3 and .profiles.iteratorProxyMap.variants == 2 * .profiles.iteratorProxyMap.files
  and .profiles.typedOtherSet.files >= 8 and .profiles.typedOtherSet.variants == 2 * .profiles.typedOtherSet.files
  and .profiles.atomicImmediate.files >= 4 and .profiles.atomicImmediate.variants == 2 * .profiles.atomicImmediate.files
  and .profiles.typedSliceDetach.files >= 12 and .profiles.typedSliceDetach.variants == 2 * .profiles.typedSliceDetach.files
  and .profiles.iteratorProxyField.files >= 1 and .profiles.iteratorProxyField.variants == 2 * .profiles.iteratorProxyField.files
  and .profiles.asyncAtomicImmediate.files >= 8 and .profiles.asyncAtomicImmediate.variants == 2 * .profiles.asyncAtomicImmediate.files
  and .profiles.typedWindowAlias.files >= 4 and .profiles.typedWindowAlias.variants == 2 * .profiles.typedWindowAlias.files
  and .profiles.typedWindowAliasValues.files >= 4 and .profiles.typedWindowAliasValues.variants == 2 * .profiles.typedWindowAliasValues.files
  and .profiles.iteratorProxyBatch.files >= 1 and .profiles.iteratorProxyBatch.variants == 2 * .profiles.iteratorProxyBatch.files
  and .profiles.atomicNotify.files >= 1 and .profiles.atomicNotify.variants == 2 * .profiles.atomicNotify.files
  and .profiles.atomicNotifyNaN.files >= 1 and .profiles.atomicNotifyNaN.variants == 2 * .profiles.atomicNotifyNaN.files
  and .profiles.iteratorQuota.files >= 5 and .profiles.iteratorQuota.variants == 2 * .profiles.iteratorQuota.files
  and .profiles.typedRABStable.files >= 6 and .profiles.typedRABStable.variants == 2 * .profiles.typedRABStable.files
  and .profiles.typedRABStableArray.files >= 3 and .profiles.typedRABStableArray.variants == 2 * .profiles.typedRABStableArray.files
  and .profiles.typedRABLocate.files >= 4 and .profiles.typedRABLocate.variants == 2 * .profiles.typedRABLocate.files
  and .profiles.iteratorNestedResume.files >= 3 and .profiles.iteratorNestedResume.variants == 2 * .profiles.iteratorNestedResume.files
  and .profiles.typedRABViews.files >= 3 and .profiles.typedRABViews.variants == 2 * .profiles.typedRABViews.files
  and .profiles.atomicViews.files >= 16 and .profiles.atomicViews.variants == 2 * .profiles.atomicViews.files
  and .profiles.iteratorMapped.files >= 5 and .profiles.iteratorMapped.variants == 2 * .profiles.iteratorMapped.files
  and .profiles.typedRABResult.files >= 2 and .profiles.typedRABResult.variants == 2 * .profiles.typedRABResult.files
  and .profiles.typedRABAt.files >= 2 and .profiles.typedRABAt.variants == 2 * .profiles.typedRABAt.files
  and .profiles.atomicStoreViews.files >= 2 and .profiles.atomicStoreViews.variants == 2 * .profiles.atomicStoreViews.files
  and .profiles.atomicLockFreeBig.files >= 1 and .profiles.atomicLockFreeBig.variants == 2 * .profiles.atomicLockFreeBig.files
  and ([.differences.proofs[] | select(.profile == "atomicLockFree")] | length) == 1
  and .profiles.atomicLockFreeStable.files >= 1 and .profiles.atomicLockFreeStable.variants == 2 * .profiles.atomicLockFreeStable.files
  and .profiles.iteratorForeignWrapper.files >= 1 and .profiles.iteratorForeignWrapper.variants == 2 * .profiles.iteratorForeignWrapper.files
  and .profiles.atomicPauseConstructor.files >= 1 and .profiles.atomicPauseConstructor.variants == 2 * .profiles.atomicPauseConstructor.files
  and .profiles.atomicPause.files >= 1 and .profiles.atomicPause.variants == 2 * .profiles.atomicPause.files
  and .profiles.typedRABWindow.files >= 2 and .profiles.typedRABWindow.variants == 2 * .profiles.typedRABWindow.files
  and .profiles.iteratorGuestLazy.files >= 1 and .profiles.iteratorGuestLazy.variants == 2 * .profiles.iteratorGuestLazy.files
  and .profiles.iteratorGuestHelper.files >= 1 and .profiles.iteratorGuestHelper.variants == 2 * .profiles.iteratorGuestHelper.files
  and .profiles.typedCtorCopy.files >= 13 and .profiles.typedCtorCopy.variants == 2 * .profiles.typedCtorCopy.files
  and .profiles.asyncAtomicNotify.files >= 3 and .profiles.asyncAtomicNotify.variants == 2 * .profiles.asyncAtomicNotify.files
  and .profiles.iteratorResultCopy.files >= 2 and .profiles.iteratorResultCopy.variants == 2 * .profiles.iteratorResultCopy.files
  and .profiles.asyncAtomicDeadline.files >= 1 and .profiles.asyncAtomicDeadline.variants == 2 * .profiles.asyncAtomicDeadline.files
  and .profiles.iteratorMethodChain.files >= 1 and .profiles.iteratorMethodChain.variants == 2 * .profiles.iteratorMethodChain.files
  and .profiles.typedRABLength.files >= 7 and .profiles.typedRABLength.variants == 2 * .profiles.typedRABLength.files
  and .profiles.typedRABTracking.files >= 3 and .profiles.typedRABTracking.variants == 2 * .profiles.typedRABTracking.files
  and .profiles.iteratorMethodPair.files >= 1 and .profiles.iteratorMethodPair.variants == 2 * .profiles.iteratorMethodPair.files
  and .profiles.typedRABProbe.files >= 5 and .profiles.typedRABProbe.variants == 2 * .profiles.typedRABProbe.files
  and .profiles.typedRABProbeDirect.files >= 2 and .profiles.typedRABProbeDirect.variants == 2 * .profiles.typedRABProbeDirect.files
  and .profiles.typedRABProbeHelpers.files >= 2 and .profiles.typedRABProbeHelpers.variants == 2 * .profiles.typedRABProbeHelpers.files
  and .profiles.typedRABFloat.files >= 3 and .profiles.typedRABFloat.variants == 2 * .profiles.typedRABFloat.files
  and .profiles.atomicAgent.files >= 8 and .profiles.atomicAgent.variants == 2 * .profiles.atomicAgent.files
  and .profiles.typedRABBackward.files >= 1 and .profiles.typedRABBackward.variants == 2 * .profiles.typedRABBackward.files
  and .profiles.iteratorHTMLDDA.files >= 3 and .profiles.iteratorHTMLDDA.variants == 2 * .profiles.iteratorHTMLDDA.files
  and .profiles.typedRABRestored.files >= 2 and .profiles.typedRABRestored.variants == 2 * .profiles.typedRABRestored.files
  and .profiles.iteratorHTMLDDAFilter.files >= 1 and .profiles.iteratorHTMLDDAFilter.variants == 2 * .profiles.iteratorHTMLDDAFilter.files
  and .profiles.typedRABPrototype.files >= 1 and .profiles.typedRABPrototype.variants == 2 * .profiles.typedRABPrototype.files
  and .profiles.asyncAtomicAgent.files >= 10 and .profiles.asyncAtomicAgent.variants == 2 * .profiles.asyncAtomicAgent.files
  and .profiles.typedRABExhausted.files >= 2 and .profiles.typedRABExhausted.variants == 2 * .profiles.typedRABExhausted.files
  and .profiles.htmlDDAOperators.files >= 16 and .profiles.htmlDDAOperators.variants == 2 * .profiles.htmlDDAOperators.files
  and .profiles.htmlDDAProtocol.files >= 6 and .profiles.htmlDDAProtocol.variants == 2 * .profiles.htmlDDAProtocol.files
  and .profiles.asyncAtomicFast.files >= 8 and .profiles.asyncAtomicFast.variants == 2 * .profiles.asyncAtomicFast.files
  and .profiles.typedFromDetach.files >= 3 and .profiles.typedFromDetach.variants == 2 * .profiles.typedFromDetach.files
  and .profiles.typedFromShrink.files >= 3 and .profiles.typedFromShrink.variants == 2 * .profiles.typedFromShrink.files
  and .profiles.htmlDDADefaults.files >= 5 and .profiles.htmlDDADefaults.variants == 2 * .profiles.htmlDDADefaults.files
  and .profiles.typedOfEdit.files >= 1 and .profiles.typedOfEdit.variants == 2 * .profiles.typedOfEdit.files
  and .profiles.asyncAtomicExpiry.files >= 2 and .profiles.asyncAtomicExpiry.variants == 2 * .profiles.asyncAtomicExpiry.files
  and .profiles.htmlDDAFrom.files >= 1 and .profiles.htmlDDAFrom.variants == 2 * .profiles.htmlDDAFrom.files
  and .profiles.htmlDDATypedFrom.files >= 1 and .profiles.htmlDDATypedFrom.variants == 2 * .profiles.htmlDDATypedFrom.files
  and .profiles.typedFromTruncate.files >= 1 and .profiles.typedFromTruncate.variants == 2 * .profiles.typedFromTruncate.files
  and .profiles.htmlDDAAsync.files >= 1 and .profiles.htmlDDAAsync.variants == 2 * .profiles.htmlDDAAsync.files
  and .profiles.htmlDDADelegate.files >= 4 and .profiles.htmlDDADelegate.variants == 2 * .profiles.htmlDDADelegate.files
  and .profiles.asyncAtomicBoundary.files >= 2 and .profiles.asyncAtomicBoundary.variants == 2 * .profiles.asyncAtomicBoundary.files
  and .profiles.typedCtorObject.files >= 5 and .profiles.typedCtorObject.variants == 2 * .profiles.typedCtorObject.files
  and .profiles.htmlDDAHeritage.files >= 2 and .profiles.htmlDDAHeritage.variants == 2 * .profiles.htmlDDAHeritage.files
  and .profiles.typedCtorPop.files >= 1 and .profiles.typedCtorPop.variants == 2 * .profiles.typedCtorPop.files
  and .profiles.typedRABSpan.files >= 2 and .profiles.typedRABSpan.variants == 2 * .profiles.typedRABSpan.files
  and .profiles.typedRABOffset.files >= 1 and .profiles.typedRABOffset.variants == 2 * .profiles.typedRABOffset.files
  and .profiles.htmlDDAReflect.files >= 1 and .profiles.htmlDDAReflect.variants == 2 * .profiles.htmlDDAReflect.files
  and .profiles.typedRABSlice.files >= 2 and .profiles.typedRABSlice.variants == 2 * .profiles.typedRABSlice.files
  and .profiles.typedRABSpecies.files >= 1 and .profiles.typedRABSpecies.variants == 2 * .profiles.typedRABSpecies.files
  and .profiles.htmlDDANullish.files >= 1 and .profiles.htmlDDANullish.variants == 2 * .profiles.htmlDDANullish.files
  and .profiles.typedSliceAlias.files >= 1 and .profiles.typedSliceAlias.variants == 2 * .profiles.typedSliceAlias.files
  and .profiles.iteratorSymbolWrite.files >= 1 and .profiles.iteratorSymbolWrite.variants == 2 * .profiles.iteratorSymbolWrite.files
  and .profiles.iteratorInvalidInner.files >= 1 and .profiles.iteratorInvalidInner.variants == 2 * .profiles.iteratorInvalidInner.files
  and .profiles.iteratorFlatDelegate.files >= 1 and .profiles.iteratorFlatDelegate.variants == 2 * .profiles.iteratorFlatDelegate.files
  and .profiles.typedSortGate.files >= 4 and .profiles.typedSortGate.variants == 2 * .profiles.typedSortGate.files
  and .profiles.typedChangeInvalid.files >= 2 and .profiles.typedChangeInvalid.variants == 2 * .profiles.typedChangeInvalid.files
  and .profiles.typedChangeBorrow.files >= 1 and .profiles.typedChangeBorrow.variants == 2 * .profiles.typedChangeBorrow.files
  and .profiles.typedSetOffset.files >= 6 and .profiles.typedSetOffset.variants == 2 * .profiles.typedSetOffset.files
  and .profiles.typedFillCoerce.files >= 3 and .profiles.typedFillCoerce.variants == 2 * .profiles.typedFillCoerce.files
  and .profiles.typedSetCoerce.files >= 2 and .profiles.typedSetCoerce.variants == 2 * .profiles.typedSetCoerce.files
  and .profiles.typedSetResize.files >= 4 and .profiles.typedSetResize.variants == 2 * .profiles.typedSetResize.files
  and .profiles.typedSetCastResize.files >= 1 and .profiles.typedSetCastResize.variants == 2 * .profiles.typedSetCastResize.files
  and .profiles.typedSetRetry.files >= 2 and .profiles.typedSetRetry.variants == 2 * .profiles.typedSetRetry.files
  and .profiles.typedImmutableGate.files >= 5 and .profiles.typedImmutableGate.variants == 2 * .profiles.typedImmutableGate.files
  and .profiles.typedImmutableSpecies.files >= 3 and .profiles.typedImmutableSpecies.variants == 2 * .profiles.typedImmutableSpecies.files
  and .profiles.atomicRetry.files >= 4 and .profiles.atomicRetry.variants == 2 * .profiles.atomicRetry.files
  and .profiles.typedImmutableCreate.files >= 2 and .profiles.typedImmutableCreate.variants == 2 * .profiles.typedImmutableCreate.files
  and .profiles.typedImmutableDescriptor.files >= 1 and .profiles.typedImmutableDescriptor.variants == 2 * .profiles.typedImmutableDescriptor.files
  and .profiles.typedImmutableDefine.files >= 1 and .profiles.typedImmutableDefine.variants == 2 * .profiles.typedImmutableDefine.files
  and .profiles.typedChangePreserves.files >= 3 and .profiles.typedChangePreserves.variants == 2 * .profiles.typedChangePreserves.files
  and .profiles.typedImmutableBufferBrand.files >= 3 and .profiles.typedImmutableBufferBrand.variants == 2 * .profiles.typedImmutableBufferBrand.files
  and .profiles.typedImmutableBufferMethod.files >= 6 and .profiles.typedImmutableBufferMethod.variants == 2 * .profiles.typedImmutableBufferMethod.files
  and .profiles.typedImmutableBufferSurface.files >= 3 and .profiles.typedImmutableBufferSurface.variants == 2 * .profiles.typedImmutableBufferSurface.files
  and .profiles.typedImmutableBufferConstructor.files >= 2 and .profiles.typedImmutableBufferConstructor.variants == 2 * .profiles.typedImmutableBufferConstructor.files
  and .profiles.typedImmutableBufferProtect.files >= 3 and .profiles.typedImmutableBufferProtect.variants == 2 * .profiles.typedImmutableBufferProtect.files
  and .profiles.typedImmutableBufferDetach.files >= 1 and .profiles.typedImmutableBufferDetach.variants == 2 * .profiles.typedImmutableBufferDetach.files
  and .profiles.typedImmutableBufferReentry.files >= 1 and .profiles.typedImmutableBufferReentry.variants == 2 * .profiles.typedImmutableBufferReentry.files
  and .profiles.scalarArgument.files >= 8 and .profiles.scalarArgument.variants == 2 * .profiles.scalarArgument.files
  and .profiles.numberSpelling.files >= 7 and .profiles.numberSpelling.variants == 2 * .profiles.numberSpelling.files
  and .profiles.numberHooks.files >= 3 and .profiles.numberHooks.variants == 2 * .profiles.numberHooks.files
  and .profiles.numberBoxed.files >= 1 and .profiles.numberBoxed.variants == 2 * .profiles.numberBoxed.files
  and .profiles.mathGather.files >= 7 and .profiles.mathGather.variants == 2 * .profiles.mathGather.files
  and .profiles.mathNaN.files >= 3 and .profiles.mathNaN.variants == 2 * .profiles.mathNaN.files
  and .profiles.mathAngle.files >= 4 and .profiles.mathAngle.variants == 2 * .profiles.mathAngle.files
  and .profiles.mathDual.files >= 2 and .profiles.mathDual.variants == 2 * .profiles.mathDual.files
  and .profiles.mathRound.files >= 1 and .profiles.mathRound.variants == 2 * .profiles.mathRound.files
  and .profiles.mathScalar.files >= 4 and .profiles.mathScalar.variants == 2 * .profiles.mathScalar.files
  and .profiles.mathRandom.files >= 1 and .profiles.mathRandom.variants == 2 * .profiles.mathRandom.files
  and .profiles.mathHalf.files >= 1 and .profiles.mathHalf.variants == 2 * .profiles.mathHalf.files
  and .profiles.mathSqrt.files >= 1 and .profiles.mathSqrt.variants == 2 * .profiles.mathSqrt.files
  and .profiles.scalarConstructor.files >= 2 and .profiles.scalarConstructor.variants == 2 * .profiles.scalarConstructor.files
  and .profiles.scalarConstructorProbe.files >= 1 and .profiles.scalarConstructorProbe.variants == 2 * .profiles.scalarConstructorProbe.files
  and .profiles.scalarConstructorStrict.files >= 1 and .profiles.scalarConstructorStrict.variants == .profiles.scalarConstructorStrict.files
  and .profiles.typedImmutableDataView.files >= 11 and .profiles.typedImmutableDataView.variants == 2 * .profiles.typedImmutableDataView.files
  and .profiles.typedImmutableBufferCopy.files >= 2 and .profiles.typedImmutableBufferCopy.variants == 2 * .profiles.typedImmutableBufferCopy.files
  and .profiles.typedImmutableBufferSlice.files >= 2 and .profiles.typedImmutableBufferSlice.variants == 2 * .profiles.typedImmutableBufferSlice.files
  and .profiles.typedImmutableBufferSliceDetach.files >= 4 and .profiles.typedImmutableBufferSliceDetach.variants == 2 * .profiles.typedImmutableBufferSliceDetach.files
  and ([.differences.proofs[] | select(.profile == "typedImmutableUint8") | [.path, .sha256]] | sort) == [
    ["test/built-ins/Uint8Array/prototype/setFromBase64/throws-when-target-is-backed-by-immutable-arraybuffer.js","fee923a3c18559334074de13d909df5121a3231fbc5590a73295679a21924b4c"],
    ["test/built-ins/Uint8Array/prototype/setFromHex/throws-when-target-is-backed-by-immutable-arraybuffer.js","073d49425690beff81d18ed6e2048453fe5242bd0eed3f76d8672a9fbec9d756"]
  ]
  and .profiles.typedImmutableBufferConversions.files >= 2 and .profiles.typedImmutableBufferConversions.variants == 2 * .profiles.typedImmutableBufferConversions.files
  and .profiles.typedImmutableAtomic.files >= 9 and .profiles.typedImmutableAtomic.variants == 2 * .profiles.typedImmutableAtomic.files
  and .profiles.typedSetSameResize.files >= 1 and .profiles.typedSetSameResize.variants == 2 * .profiles.typedSetSameResize.files
  and .profiles.typedSliceCast.files >= 2 and .profiles.typedSliceCast.variants == 2 * .profiles.typedSliceCast.files
  and .profiles.mathExact.files >= 103 and .profiles.mathExact.variants == 2 * .profiles.mathExact.files
  and .profiles.intrinsicPresence.files >= 42 and .profiles.intrinsicPresence.variants == 2 * .profiles.intrinsicPresence.files
  and .profiles.typedNaNCopy.files >= 2 and .profiles.typedNaNCopy.variants == 2 * .profiles.typedNaNCopy.files
  and .profiles.typedNaNOrigin.files >= 2 and .profiles.typedNaNOrigin.variants == 2 * .profiles.typedNaNOrigin.files
  and .profiles.typedNaNCompare.files >= 3 and .profiles.typedNaNCompare.variants == 2 * .profiles.typedNaNCompare.files
  and .profiles.typedRABMapSpecies.files >= 2 and .profiles.typedRABMapSpecies.variants == 2 * .profiles.typedRABMapSpecies.files
  and .profiles.jsonDirect.files >= 34 and .profiles.jsonDirect.variants == 2 * .profiles.jsonDirect.files
  and .profiles.jsonControlLoop.files >= 10 and .profiles.jsonControlLoop.variants == 2 * .profiles.jsonControlLoop.files
  and .profiles.jsonMember.files >= 2 and .profiles.jsonMember.variants == 2 * .profiles.jsonMember.files
  and .profiles.typedRABCopy.files >= 2 and .profiles.typedRABCopy.variants == 2 * .profiles.typedRABCopy.files
  and .profiles.jsonCoercion.files >= 2 and .profiles.jsonCoercion.variants == 2 * .profiles.jsonCoercion.files
  and .profiles.typedRABFill.files >= 1 and .profiles.typedRABFill.variants == 2 * .profiles.typedRABFill.files
  and .profiles.typedRABFillOne.files >= 1 and .profiles.typedRABFillOne.variants == 2 * .profiles.typedRABFillOne.files
  and .profiles.typedRABBound.files >= 1 and .profiles.typedRABBound.variants == 2 * .profiles.typedRABBound.files
  and .profiles.jsonReviver.files >= 1 and .profiles.jsonReviver.variants == 2 * .profiles.jsonReviver.files
  and .profiles.jsonReviverOrder.files >= 1 and .profiles.jsonReviverOrder.variants == 2 * .profiles.jsonReviverOrder.files
  and .profiles.typedRABZero.files >= 1 and .profiles.typedRABZero.variants == 2 * .profiles.typedRABZero.files
  and .profiles.jsonLocked.files >= 4 and .profiles.jsonLocked.variants == 2 * .profiles.jsonLocked.files
  and .profiles.jsonInherited.files >= 2 and .profiles.jsonInherited.variants == 2 * .profiles.jsonInherited.files
  and .profiles.jsonGetter.files >= 1 and .profiles.jsonGetter.variants == 2 * .profiles.jsonGetter.files
  and .profiles.typedSubDetach.files >= 1 and .profiles.typedSubDetach.variants == 2 * .profiles.typedSubDetach.files
  and .profiles.jsonTrap.files >= 8 and .profiles.jsonTrap.variants == 2 * .profiles.jsonTrap.files
  and .profiles.jsonVisibility.files >= 1 and .profiles.jsonVisibility.variants == 2 * .profiles.jsonVisibility.files
  and .profiles.typedCtorBacked.files >= 2 and .profiles.typedCtorBacked.variants == 2 * .profiles.typedCtorBacked.files
  and .profiles.typedCtorSubclass.files >= 1 and .profiles.typedCtorSubclass.variants == 2 * .profiles.typedCtorSubclass.files
  and .profiles.jsonWrapper.files >= 1 and .profiles.jsonWrapper.variants == 2 * .profiles.jsonWrapper.files
  and .profiles.jsonSourceScalar.files >= 1 and .profiles.jsonSourceScalar.variants == 2 * .profiles.jsonSourceScalar.files
  and .profiles.typedCopyOffset.files >= 1 and .profiles.typedCopyOffset.variants == 2 * .profiles.typedCopyOffset.files
  and .profiles.jsonSourceContainer.files >= 2 and .profiles.jsonSourceContainer.variants == 2 * .profiles.jsonSourceContainer.files
  and .profiles.typedRABBatch.files >= 3 and .profiles.typedRABBatch.variants == 2 * .profiles.typedRABBatch.files
  and .profiles.jsonForwardAppend.files >= 1 and .profiles.jsonForwardAppend.variants == 2 * .profiles.jsonForwardAppend.files
  and .profiles.typedRABOrigin.files >= 1 and .profiles.typedRABOrigin.variants == 2 * .profiles.typedRABOrigin.files
  and .profiles.jsonForwardReplace.files >= 1 and .profiles.jsonForwardReplace.variants == 2 * .profiles.jsonForwardReplace.files
  and .profiles.typedRABSetSource.files >= 1 and .profiles.typedRABSetSource.variants == 2 * .profiles.typedRABSetSource.files
  and .profiles.jsonStringify.files >= 18 and .profiles.jsonStringify.variants == 2 * .profiles.jsonStringify.files
  and .profiles.typedRABSetTarget.files >= 1 and .profiles.typedRABSetTarget.variants == 2 * .profiles.typedRABSetTarget.files
  and .profiles.jsonStringMethods.files >= 12 and .profiles.jsonStringMethods.variants == 2 * .profiles.jsonStringMethods.files
  and .profiles.typedMixedSet.files >= 1 and .profiles.typedMixedSet.variants == 2 * .profiles.typedMixedSet.files
  and .profiles.jsonStringNumber.files >= 1 and .profiles.jsonStringNumber.variants == 2 * .profiles.jsonStringNumber.files
  and .profiles.jsonStringEscapes.files >= 1 and .profiles.jsonStringEscapes.variants == 2 * .profiles.jsonStringEscapes.files
  and .profiles.jsonStringProxy.files >= 6 and .profiles.jsonStringProxy.variants == 2 * .profiles.jsonStringProxy.files
  and .profiles.jsonStringProxyRealm.files >= 1 and .profiles.jsonStringProxyRealm.variants == 2 * .profiles.jsonStringProxyRealm.files
  and .profiles.jsonCallback.files >= 8 and .profiles.jsonCallback.variants == 2 * .profiles.jsonCallback.files
  and .profiles.jsonBigInt.files >= 3 and .profiles.jsonBigInt.variants == 2 * .profiles.jsonBigInt.files
  and .profiles.jsonBigIntRealm.files >= 1 and .profiles.jsonBigIntRealm.variants == 2 * .profiles.jsonBigIntRealm.files
  and .profiles.methodConstructors.files >= 2 and .profiles.methodConstructors.variants == 2 * .profiles.methodConstructors.files
  and .profiles.typedSortResize.files >= 2 and .profiles.typedSortResize.variants == 2 * .profiles.typedSortResize.files
  and .profiles.jsonRaw.files >= 2 and .profiles.jsonRaw.variants == 2 * .profiles.jsonRaw.files
  and .profiles.jsonRawBrand.files >= 1 and .profiles.jsonRawBrand.variants == 2 * .profiles.jsonRawBrand.files
  and .profiles.jsonRawShape.files >= 1 and .profiles.jsonRawShape.variants == 2 * .profiles.jsonRawShape.files
  and .profiles.typedSortStable.files >= 1 and .profiles.typedSortStable.variants == 2 * .profiles.typedSortStable.files
  and .profiles.jsonRawWrite.files >= 1 and .profiles.jsonRawWrite.variants == 2 * .profiles.jsonRawWrite.files
  and .profiles.jsonNamespace.files >= 3 and .profiles.jsonNamespace.variants == 2 * .profiles.jsonNamespace.files
  and .profiles.jsonGetterOrder.files >= 2 and .profiles.jsonGetterOrder.variants == 2 * .profiles.jsonGetterOrder.files
  and .profiles.jsonReplacerHolder.files >= 1 and .profiles.jsonReplacerHolder.variants == 2 * .profiles.jsonReplacerHolder.files
  and .profiles.jsonArrayExit.files >= 2 and .profiles.jsonArrayExit.variants == 2 * .profiles.jsonArrayExit.files
  and .profiles.jsonNonHook.files >= 1 and .profiles.jsonNonHook.variants == 2 * .profiles.jsonNonHook.files
  and .profiles.jsonIgnoredKeys.files >= 1 and .profiles.jsonIgnoredKeys.variants == 2 * .profiles.jsonIgnoredKeys.files
  and .profiles.jsonHookArguments.files >= 1 and .profiles.jsonHookArguments.variants == 2 * .profiles.jsonHookArguments.files
  and .profiles.jsonReplacerSwitch.files >= 1 and .profiles.jsonReplacerSwitch.variants == 2 * .profiles.jsonReplacerSwitch.files
  and .profiles.jsonReplacerAppend.files >= 1 and .profiles.jsonReplacerAppend.variants == 2 * .profiles.jsonReplacerAppend.files
  and .profiles.jsonReplacerArguments.files >= 1 and .profiles.jsonReplacerArguments.variants == 2 * .profiles.jsonReplacerArguments.files
  and .profiles.jsonRawRoundTrip.files >= 1 and .profiles.jsonRawRoundTrip.variants == 2 * .profiles.jsonRawRoundTrip.files
  and .profiles.arraySortResize.files >= 2 and .profiles.arraySortResize.variants == 2 * .profiles.arraySortResize.files
  and .profiles.arrayLocaleArgs.files >= 1 and .profiles.arrayLocaleArgs.variants == 2 * .profiles.arrayLocaleArgs.files
  and .profiles.arrayJoinGrowth.files >= 2 and .profiles.arrayJoinGrowth.variants == 2 * .profiles.arrayJoinGrowth.files
  and .profiles.arrayCoercion.files >= 8 and .profiles.arrayCoercion.variants == 2 * .profiles.arrayCoercion.files
  and .profiles.arraySigned.files >= 3 and .profiles.arraySigned.variants == 2 * .profiles.arraySigned.files
  and .profiles.arrayBoundary.files >= 2 and .profiles.arrayBoundary.variants == 2 * .profiles.arrayBoundary.files
  and .profiles.arrayIntrinsic.files >= 1 and .profiles.arrayIntrinsic.variants == 2 * .profiles.arrayIntrinsic.files
  and .profiles.arrayShorten.files >= 2 and .profiles.arrayShorten.variants == 2 * .profiles.arrayShorten.files
  and .profiles.arraySortPairSloppy.files >= 1 and .profiles.arraySortPairSloppy.variants == .profiles.arraySortPairSloppy.files
  and .profiles.arrayBare.files >= 1 and .profiles.arrayBare.variants == 2 * .profiles.arrayBare.files
  and .profiles.arraySpliceWrites.files >= 1 and .profiles.arraySpliceWrites.variants == 2 * .profiles.arraySpliceWrites.files
  and .profiles.arraySpliceWritesLog.files >= 1 and .profiles.arraySpliceWritesLog.variants == 2 * .profiles.arraySpliceWritesLog.files
  and .profiles.globalVisibility.files >= 12 and .profiles.globalVisibility.variants == 2 * .profiles.globalVisibility.files
  and .profiles.globalVisibilityEval.files >= 8 and .profiles.globalVisibilityEval.variants == 2 * .profiles.globalVisibilityEval.files
  and .profiles.globalPrimitive.files >= 7 and .profiles.globalPrimitive.variants == 2 * .profiles.globalPrimitive.files
  and .profiles.globalPrimitiveSloppy.files >= 7 and .profiles.globalPrimitiveSloppy.variants == .profiles.globalPrimitiveSloppy.files
  and .profiles.globalPrimitiveStrict.files >= 1 and .profiles.globalPrimitiveStrict.variants == .profiles.globalPrimitiveStrict.files
  and .profiles.globalPrimitiveEval.files >= 1 and .profiles.globalPrimitiveEval.variants == 2 * .profiles.globalPrimitiveEval.files
  and .profiles.globalIdentity.files >= 6 and .profiles.globalIdentity.variants == 2 * .profiles.globalIdentity.files
  and .profiles.globalIdentityStrict.files >= 2 and .profiles.globalIdentityStrict.variants == .profiles.globalIdentityStrict.files
  and .profiles.evalBuiltin.files >= 5 and .profiles.evalBuiltin.variants == 2 * .profiles.evalBuiltin.files
  and .profiles.evalBuiltinProperty.files >= 1 and .profiles.evalBuiltinProperty.variants == 2 * .profiles.evalBuiltinProperty.files
  and .profiles.evalBuiltinPrivate.files >= 1 and .profiles.evalBuiltinPrivate.variants == 2 * .profiles.evalBuiltinPrivate.files
  and .profiles.errorRender.files >= 11 and .profiles.errorRender.variants == 2 * .profiles.errorRender.files
  and .profiles.errorAbrupt.files >= 9 and .profiles.errorAbrupt.variants == 2 * .profiles.errorAbrupt.files
  and .profiles.errorPrototype.files >= 6 and .profiles.errorPrototype.variants == 2 * .profiles.errorPrototype.files
  and .profiles.errorPrototypeProperty.files >= 2 and .profiles.errorPrototypeProperty.variants == 2 * .profiles.errorPrototypeProperty.files
  and .profiles.errorIdentity.files >= 8 and .profiles.errorIdentity.variants == 2 * .profiles.errorIdentity.files
  and .profiles.errorIdentityConstructor.files >= 1 and .profiles.errorIdentityConstructor.variants == 2 * .profiles.errorIdentityConstructor.files
  and .profiles.errorIdentityCross.files >= 1 and .profiles.errorIdentityCross.variants == 2 * .profiles.errorIdentityCross.files
  and .profiles.errorIdentityDynamic.files >= 1 and .profiles.errorIdentityDynamic.variants == 2 * .profiles.errorIdentityDynamic.files
  and .profiles.errorCause.files >= 3 and .profiles.errorCause.variants == 2 * .profiles.errorCause.files
  and .profiles.errorCauseNative.files >= 2 and .profiles.errorCauseNative.variants == 2 * .profiles.errorCauseNative.files
  and .profiles.errorSequence.files >= 3 and .profiles.errorSequence.variants == 2 * .profiles.errorSequence.files
  and .profiles.errorSequenceArray.files >= 1 and .profiles.errorSequenceArray.variants == 2 * .profiles.errorSequenceArray.files
  and .profiles.aggregateFields.files >= 2 and .profiles.aggregateFields.variants == 2 * .profiles.aggregateFields.files
  and .profiles.aggregateFieldsProperty.files >= 4 and .profiles.aggregateFieldsProperty.variants == 2 * .profiles.aggregateFieldsProperty.files
  and .profiles.aggregateTarget.files >= 3 and .profiles.aggregateTarget.variants == 2 * .profiles.aggregateTarget.files
  and .profiles.aggregateTargetEval.files >= 1 and .profiles.aggregateTargetEval.variants == 2 * .profiles.aggregateTargetEval.files
  and .profiles.aggregateIter.files >= 1 and .profiles.aggregateIter.variants == 2 * .profiles.aggregateIter.files
  and .profiles.aggregateIterArray.files >= 1 and .profiles.aggregateIterArray.variants == 2 * .profiles.aggregateIterArray.files
  and .profiles.aggregateIterOrder.files >= 1 and .profiles.aggregateIterOrder.variants == 2 * .profiles.aggregateIterOrder.files
  and .profiles.templateLegacyString.files >= 1 and .profiles.templateLegacyString.variants == .profiles.templateLegacyString.files
  and .profiles.stringBuild.files >= 28 and .profiles.stringBuild.variants == 2 * .profiles.stringBuild.files
  and .profiles.updateAccess.files >= 16 and .profiles.updateAccess.variants == 2 * .profiles.updateAccess.files
  and .profiles.updateCoerce.files >= 4 and .profiles.updateCoerce.variants == 2 * .profiles.updateCoerce.files
  and .profiles.stringExpression.files >= 12 and .profiles.stringExpression.variants == 2 * .profiles.stringExpression.files
  and ([.differences.proofs[] | select(.profile == "updateEnv")] | length) == 12
  and .profiles.updateEnv.files >= 16 and .profiles.updateEnv.variants == .profiles.updateEnv.files
  and .profiles.stringGetter.files >= 12 and .profiles.stringGetter.variants == 2 * .profiles.stringGetter.files
  and .profiles.stringForm.files >= 129 and .profiles.stringForm.variants == 2 * .profiles.stringForm.files
  and .profiles.update.files >= 56 and .profiles.update.variants == 2 * .profiles.update.files
  and .profiles.compoundName.files >= 9 and .profiles.compoundName.variants == 2 * .profiles.compoundName.files
  and .profiles.compoundPrivate.files >= 67 and .profiles.compoundPrivate.variants == 2 * .profiles.compoundPrivate.files
  and .profiles.compoundAccess.files >= 36 and .profiles.compoundAccess.variants == 2 * .profiles.compoundAccess.files
  and .profiles.unicodeBindings.files >= 32 and .profiles.unicodeBindings.variants == 2 * .profiles.unicodeBindings.files
  and .profiles.classSets.files >= 108 and .profiles.classSets.variants == 2 * .profiles.classSets.files
  and .profiles.propertyEscapes.files >= 362 and .profiles.propertyEscapes.variants == 2 * .profiles.propertyEscapes.files
  and .profiles.unicodeDeclarations.files >= 112 and .profiles.unicodeDeclarations.variants == 2 * .profiles.unicodeDeclarations.files
  and .profiles.compoundMissing.files >= 34 and .profiles.compoundMissing.variants == 2 * .profiles.compoundMissing.files
  and .profiles.compoundMissingStrict.files >= 3 and .profiles.compoundMissingStrict.variants == .profiles.compoundMissingStrict.files
  and .profiles.compoundWrite.files >= 48 and .profiles.compoundWrite.variants == .profiles.compoundWrite.files
  and .profiles.stringCalls.files >= 91 and .profiles.stringCalls.variants == 2 * .profiles.stringCalls.files
  and ([.differences.proofs[] | select(.profile == "compoundEnv")] | length) == 44
  and .profiles.compoundEnv.files >= 22 and .profiles.compoundEnv.variants == .profiles.compoundEnv.files
  and .profiles.stringRegExp.files >= 6 and .profiles.stringRegExp.variants == 2 * .profiles.stringRegExp.files
  and .profiles.compound.files >= 210 and .profiles.compound.variants == 2 * .profiles.compound.files;

def textAndBuiltins:
  .profiles.stringPosition.files >= 33 and .profiles.stringPosition.variants == 2 * .profiles.stringPosition.files
  and .profiles.stringSearch.files >= 67 and .profiles.stringSearch.variants == 2 * .profiles.stringSearch.files
  and .profiles.symbolConversion.files >= 1 and .profiles.symbolConversion.variants == 2 * .profiles.symbolConversion.files
  and .profiles.symbolInstance.files >= 2 and .profiles.symbolInstance.variants == 2 * .profiles.symbolInstance.files
  and .profiles.symbolMethod.files >= 16 and .profiles.symbolMethod.variants == 2 * .profiles.symbolMethod.files
  and .profiles.objectLineage.files >= 57 and .profiles.objectLineage.variants >= 114
  and .profiles.objectBox.files >= 69 and .profiles.objectBox.variants >= 138
  and .profiles.bigIntMethodRealm.files >= 1 and .profiles.bigIntMethodRealm.variants >= 2
  and .profiles.primitiveConstructor.files >= 2 and .profiles.primitiveConstructor.variants >= 4
  and .profiles.primitiveNew.files >= 1 and .profiles.primitiveNew.variants >= 2
  and .profiles.bigIntMethod.files >= 12 and .profiles.bigIntMethod.variants >= 24
  and .profiles.bigIntWidth.files >= 20 and .profiles.bigIntWidth.variants >= 40
  and .profiles.bigIntConversion.files >= 16 and .profiles.bigIntConversion.variants >= 32
  and .profiles.intrinsicIntegrity.files >= 74 and .profiles.intrinsicIntegrity.variants >= 148
  and .profiles.intrinsicOwn.files >= 203 and .profiles.intrinsicOwn.variants >= 406
  and .profiles.ownCheck.files >= 100 and .profiles.ownCheck.variants >= 200
  and .profiles.withScope.files >= 106 and .profiles.withScope.variants >= 106
  and .profiles.withScopeTail.files >= 2 and .profiles.withScopeTail.variants >= 2
  and .profiles.dataViewHelpers.files >= 1 and .profiles.dataViewHelpers.variants >= 2
  and .profiles.dataViewHelpersProperty.files >= 2 and .profiles.dataViewHelpersProperty.variants >= 4
  and .profiles.dataViewHelpersDetach.files >= 1 and .profiles.dataViewHelpersDetach.variants >= 2
  and .profiles.functionOrigin1.files >= 1 and .profiles.functionOrigin1.variants >= 2
  and .profiles.functionOrigin2.files >= 2 and .profiles.functionOrigin2.variants >= 4
  and .profiles.functionOrigin3.files >= 2 and .profiles.functionOrigin3.variants >= 4
  and .profiles.functionOrigin4.files >= 2 and .profiles.functionOrigin4.variants >= 4
  and .profiles.dataViewBytes.files >= 90 and .profiles.dataViewBytes.variants >= 180
  and .profiles.yieldDelegate.files >= 39 and .profiles.yieldDelegate.variants >= 78
  and .profiles.yieldSpread.files >= 24 and .profiles.yieldSpread.variants >= 48
  and .profiles.yieldSpreadCompare.files >= 12 and .profiles.yieldSpreadCompare.variants >= 24
  and .profiles.generatorControl.files >= 33 and .profiles.generatorControl.variants >= 66
  and .profiles.generatorMeta.files >= 42 and .profiles.generatorMeta.variants >= 84
  and .profiles.generatorMetaProperty.files >= 23 and .profiles.generatorMetaProperty.variants >= 46
  and .profiles.generatorMetaConstructor.files >= 3 and .profiles.generatorMetaConstructor.variants >= 6
  and .profiles.errorFamily.files >= 47 and .profiles.errorFamily.variants >= 94
  and .profiles.errorFamilyProperty.files >= 35 and .profiles.errorFamilyProperty.variants >= 70
  and .profiles.errorFamilyConstructor.files >= 7 and .profiles.errorFamilyConstructor.variants >= 14
  and .profiles.typedArrayBrand.files >= 133 and .profiles.typedArrayBrand.variants >= 266
  and .profiles.typedArrayProperty.files >= 119 and .profiles.typedArrayProperty.variants >= 238
  and .profiles.typedArrayPropertyReverse.files >= 3 and .profiles.typedArrayPropertyReverse.variants >= 6
  and .profiles.objectLiteralProperties.files >= 3 and .profiles.objectLiteralProperties.variants >= 6
  and .profiles.arraySpeciesEdit.files >= 28 and .profiles.arraySpeciesEdit.variants >= 56
  and .profiles.arraySpeciesEditRealm.files >= 6 and .profiles.arraySpeciesEditRealm.variants >= 12
  and .profiles.arraySpeciesEditProperty.files >= 4 and .profiles.arraySpeciesEditProperty.variants >= 8
  and .profiles.arraySpeciesProperty.files >= 4 and .profiles.arraySpeciesProperty.variants >= 8
  and .profiles.arraySpecies.files >= 27 and .profiles.arraySpecies.variants >= 54
  and .profiles.arraySpeciesRealm.files >= 4 and .profiles.arraySpeciesRealm.variants >= 8
  and .profiles.arraySetter.files >= 9 and .profiles.arraySetter.variants >= 18
  and .profiles.arrayAccessor.files >= 60 and .profiles.arrayAccessor.variants >= 120
  and .profiles.arrayForward.files >= 40 and .profiles.arrayForward.variants >= 80
  and .profiles.inheritedCallback.files >= 72
  and .profiles.arraySort.files >= 27 and .profiles.arraySort.variants >= 54
  and .profiles.arraySortCompare.files >= 10 and .profiles.arraySortCompare.variants >= 20
  and .profiles.arrayJoin.files >= 17 and .profiles.arrayJoin.variants >= 34
  and .profiles.arrayConcat.files >= 26 and .profiles.arrayConcatCompare.files >= 7
  and .profiles.arrayRange.files >= 37 and .profiles.arrayRangeCompare.files >= 50;

def arraysAndModules:
  .profiles.arrayEdit.files >= 132 and .profiles.defaults.files >= 117
  and .profiles.privateGenerator.files >= 8 and .profiles.privateGeneratorProperties.files >= 44
  and .profiles.letLoop.files >= 2 and .profiles.letLoop.variants >= 2
  and .profiles.asyncHead.files >= 1 and .profiles.asyncNull.files >= 1
  and .profiles.descriptor.files >= 1197 and .profiles.descriptor.variants >= 2378
  and .profiles.descriptorProperties.files >= 578 and .profiles.descriptorProperties.variants >= 1154
  and .profiles.classFactory.files >= 28 and .profiles.classFactory.variants >= 42
  and .profiles.classFactoryRealm.files >= 10 and .profiles.classFactoryRealm.variants >= 13
  and .profiles.classPrivateEval.files >= 20 and .profiles.classPrivateEval.variants >= 40
  and .profiles.classEval.files >= 164 and .profiles.classEval.variants >= 320
  and .profiles.classFresh.files >= 36
  and .profiles.classStamp.files >= 33 and .profiles.classStampLog.files >= 3
  and .profiles.asyncForYield.files >= 14 and .profiles.privateScope.files >= 95
  and .profiles.asyncForWrite.files >= 148 and .profiles.asyncForWriteProperties.files >= 40
  and .profiles.async.files >= 42 and .profiles.asyncTicks.files >= 4
  and .profiles.asyncPromiseResolve.files >= 19 and .profiles.asyncPromiseResolve.variants >= 38
  and .profiles.asyncPromiseResolveHelper.files >= 4 and .profiles.asyncPromiseResolveHelper.variants >= 8
  and .profiles.asyncPromiseOrder.files >= 20 and .profiles.asyncPromiseOrder.variants >= 40
  and .profiles.asyncPromiseOrderCompare.files >= 2 and .profiles.asyncPromiseOrderCompare.variants >= 4
  and .profiles.asyncPromisePrototype.files >= 6 and .profiles.asyncPromisePrototype.variants >= 12
  and .profiles.asyncPromiseFinally.files >= 5 and .profiles.asyncPromiseFinally.variants >= 10
  and .profiles.asyncPromiseFinallyConstructor.files >= 4 and .profiles.asyncPromiseFinallyConstructor.variants >= 8
  and .profiles.asyncPromiseCapability.files >= 9 and .profiles.asyncPromiseCapability.variants >= 18
  and .profiles.asyncPromiseReaction.files >= 9 and .profiles.asyncPromiseReaction.variants >= 14
  and .profiles.asyncPromiseReactionHelper.files >= 4 and .profiles.asyncPromiseReactionHelper.variants >= 8
  and .profiles.asyncPromiseInputs.files >= 21 and .profiles.asyncPromiseInputs.variants >= 42
  and .profiles.asyncPromiseInputsHelper.files >= 5 and .profiles.asyncPromiseInputsHelper.variants >= 10
  and .profiles.asyncPromiseMixed.files >= 4 and .profiles.asyncPromiseMixed.variants >= 8
  and .profiles.asyncPromiseMixedHelper.files >= 1 and .profiles.asyncPromiseMixedHelper.variants >= 2
  and .profiles.asyncPromiseTry.files >= 3 and .profiles.asyncPromiseTry.variants >= 6
  and .profiles.asyncPromiseTryArgs.files >= 1 and .profiles.asyncPromiseTryArgs.variants >= 2
  and .profiles.promiseTry.files >= 5 and .profiles.promiseTry.variants >= 10
  and .profiles.asyncThenable.files >= 26 and .profiles.asyncThenable.variants >= 52
  and .profiles.asyncThenableHelper.files >= 2 and .profiles.asyncThenableHelper.variants >= 4
  and .profiles.asyncPromiseDispatch.files >= 18 and .profiles.asyncPromiseDispatch.variants >= 36
  and .profiles.asyncPromiseInvoke.files >= 30 and .profiles.asyncPromiseInvoke.variants >= 60
  and .profiles.asyncPromiseIter.files >= 100 and .profiles.asyncPromiseIter.variants >= 200
  and .profiles.asyncPromiseMethod.files >= 48 and .profiles.asyncPromiseSequence.files >= 10
  and .profiles.asyncBinding.files >= 1368 and .profiles.asyncBindingCompare.files >= 24
  and .profiles.asyncBindingProperties.files >= 72
  and .profiles.asyncForBinding.files >= 504 and .profiles.asyncForBindingProperties.files >= 36
  and .summary.asyncVariants.scripts == .asyncObservations
  and .profiles.arrayScript.files >= 64 and .profiles.isArrayScript.files >= 26
  and .profiles.arrayLiteral.files >= 10 and .profiles.arraySearch.files >= 212
  and .profiles.searchEffects.files >= 149
  and .profiles.arrayCallback.files >= 664 and .profiles.callbackBranch.files >= 315
  and .profiles.heritage.files >= 98 and .profiles.fieldProperties.files >= 142
  and .profiles.argumentMap.files >= 38 and .profiles.argumentMap.variants >= 46
  and .profiles.scopeEval.files >= 23 and .profiles.scopeEval.variants >= 23
  and .profiles.evalErrors.files >= 31 and .profiles.evalErrors.variants >= 32
  and .profiles.parameterScope.files >= 40 and .profiles.parameterScope.variants >= 80
  and .profiles.argumentDefaults.files >= 28 and .profiles.argumentDefaults.variants >= 56
  and .profiles.argumentEscape.files >= 2 and .profiles.argumentEscape.variants >= 4
  and .profiles.legacyCaller.files == 2 and .profiles.legacyCaller.variants == 2
  and .profiles.argumentContexts.files >= 4 and .profiles.argumentContexts.variants >= 4
  and .profiles.argumentContextsProperties.files >= 3 and .profiles.argumentContextsProperties.variants >= 5
  and .profiles.argumentProbes.files >= 18 and .profiles.argumentProbes.variants >= 27
  and .profiles.argumentProbesProperties.files >= 1 and .profiles.argumentProbesProperties.variants >= 2
  and ([.proofs[].path | select(startswith("test/language/arguments-object/"))] | length) == 263
  and .profiles.unmapped.files >= 4 and .profiles.unmapped.variants >= 7
  and .profiles.unmappedProperties.files >= 1 and .profiles.unmappedProperties.variants >= 1
  and ([.proofs[].path | select(startswith("test/language/arguments-object/unmapped/"))] | length) == 5
  and .profiles.argumentMapProperties.files >= 86 and .profiles.argumentMapProperties.variants >= 145
  and ([.proofs[].path | select(startswith("test/language/arguments-object/mapped/"))] | length) == 43
  and .profiles.objectDefaults.files >= 18 and .profiles.objectDefaults.variants >= 36
  and .profiles.functionMetadata.files >= 69 and .profiles.functionMetadata.variants >= 138
  and .profiles.functionForbidden.files >= 25 and .profiles.functionForbidden.variants >= 25
  and .profiles.classForbidden.files >= 50 and .profiles.classForbidden.variants >= 50
  and .profiles.classBindings.files >= 25 and .profiles.classBindings.variants >= 50
  and .profiles.classReturn.files >= 24 and .profiles.classReturn.variants >= 48
  and .profiles.classGrammar.files >= 38 and .profiles.classGrammar.variants >= 76
  and .profiles.classGrammarProperties.files >= 6 and .profiles.classGrammarProperties.variants >= 12
  and .profiles.computedAbrupt.files >= 29 and .profiles.computedAbrupt.variants >= 58
  and .profiles.computedYield.files >= 9 and .profiles.computedYield.variants >= 18
  and .profiles.computedDecimal.files >= 19 and .profiles.computedDecimal.variants >= 38
  and .profiles.classComputed.files >= 525 and .profiles.classElements.files >= 64
  and .profiles.spread.files >= 72 and .profiles.copy.files >= 36
  and .profiles.copyProperty.files >= 12 and .profiles.copyCompare.files >= 3
  and .profiles.superItems.files >= 24 and .profiles.superCopy.files >= 12
  and .profiles.superProperty.files >= 4 and .profiles.superCompare.files >= 1
  and .profiles.argumentCalls.files >= 110 and .profiles.argumentCalls.variants >= 220
  and .profiles.asyncArgumentCalls.files >= 60 and .profiles.asyncArgumentCalls.variants >= 120
  and .profiles.asyncClassBare.files >= 16 and .profiles.asyncClassBare.variants >= 32
  and .profiles.asyncClassAll.files >= 120 and .profiles.asyncClassAll.variants >= 240
  and .profiles.asyncElements.files >= 288 and .profiles.asyncElements.variants >= 576
  and .profiles.asyncParams.files >= 129 and .profiles.asyncParams.variants >= 258
  and .profiles.generatorPatternThrow.files >= 416 and .profiles.generatorPatternThrow.variants >= 832
  and .profiles.generatorParamThrow.files >= 24 and .profiles.generatorParamThrow.variants >= 48
  and .profiles.asyncReject.files >= 84 and .profiles.asyncReject.variants >= 168
  and .profiles.asyncGeneratorGetter.files >= 3 and .profiles.asyncGeneratorGetter.variants == 2 * .profiles.asyncGeneratorGetter.files
  and .profiles.asyncGeneratorBrand.files >= 6 and .profiles.asyncGeneratorBrand.variants == 2 * .profiles.asyncGeneratorBrand.files
  and .profiles.asyncGeneratorRequests.files >= 3 and .profiles.asyncGeneratorRequests.variants == 2 * .profiles.asyncGeneratorRequests.files
  and .profiles.asyncGeneratorAwaitRequests.files >= 1 and .profiles.asyncGeneratorAwaitRequests.variants == 2 * .profiles.asyncGeneratorAwaitRequests.files
  and .profiles.asyncGeneratorQueue.files >= 17 and .profiles.asyncGeneratorQueue.variants == 2 * .profiles.asyncGeneratorQueue.files
  and .profiles.asyncReturned.files >= 66 and .profiles.asyncReturned.variants == 2 * .profiles.asyncReturned.files
  and .profiles.asyncYieldStar.files >= 72 and .profiles.asyncYieldStar.variants >= 144
  and .profiles.asyncSpread.files >= 24 and .profiles.asyncSpread.variants >= 48
  and .profiles.asyncSpreadCompare.files >= 12 and .profiles.asyncSpreadCompare.variants >= 24
  and .profiles.asyncDelegate.files >= 588 and .profiles.asyncDelegate.variants >= 1176
  and .profiles.asyncClose.files >= 4
  and .profiles.asyncGen.files >= 388 and .profiles.assignArray.files >= 1
  and .profiles.resolution.files == 33 and .profiles.moduleRuntime.files == 8
  and all(.proofs[], .differences.proofs[];
    if (.profile == "resolution" or .profile == "moduleRuntime" or .profile == "moduleJSON" or .profile == "moduleJSONProperty" or .profile == "moduleBindings" or .profile == "moduleHashbang" or .profile == "moduleLive" or .profile == "moduleGlobal" or .profile == "moduleNamespace" or .profile == "moduleMeta" or .profile == "moduleNames" or .profile == "moduleAsyncTree" or .profile == "moduleAsyncDynamic" or .profile == "asyncSourceReject" or .profile == "asyncDynamic" or .profile == "asyncMissing" or .profile == "moduleAsyncThen" or .profile == "asyncThen" or .profile == "asyncThenGlobal"
        or .profile == "asyncDynamicForAwait" or .profile == "asyncDynamicForAwaitGenerator"
        or .profile == "asyncDynamicYieldPair" or .profile == "asyncDynamicErrored"
        or .profile == "asyncDynamicCoerce" or .profile == "asyncDynamicThis" or .profile == "asyncDynamicUpdate" or .profile == "asyncDynamicIndirect" or .profile == "asyncDynamicEval"
        or .profile == "dynamicIntrinsic" or .profile == "asyncDynamicOnce"
        or .profile == "moduleAsyncDynamicMeta" or .profile == "moduleAsyncDynamicOnce" or .profile == "asyncDynamicOnceScript"
        or .profile == "dynamicFresh" or .profile == "moduleAsyncReuse" or .profile == "asyncDynamicReuse"
        or .profile == "dynamicDeferredLeaf" or .profile == "dynamicDeferredLeafSloppy" or .profile == "asyncDeferredAbrupt"
        or .profile == "moduleDeferred" or .profile == "moduleDeferredPrivate"
        or .profile == "moduleDeferredReject" or .profile == "moduleDeferredThrow" or .profile == "moduleDeferredMissing"
        or .profile == "moduleDeferredJSON" or .profile == "moduleDeferredExotic" or .profile == "moduleDeferredTag"
        or .profile == "moduleDeferredIdentity"
        or .profile == "moduleDeferredCoordination"
        or .profile == "moduleDeferredComponent"
        or .profile == "moduleDeferredDelivery"
        or .profile == "moduleText" or .profile == "moduleBytes"
        or .profile == "moduleSchedule" or .profile == "moduleScheduleCycle"
        or .profile == "moduleCache"
        or .profile == "moduleAwaitExports" or .profile == "moduleThenExports" or .profile == "moduleImportFailure" or .profile == "moduleImportCatch"
        or .profile == "moduleDfs"
        or .profile == "moduleOverlap"
        or .profile == "moduleResourceScope" or .profile == "moduleResourceHook"
        or .profile == "moduleObject"
        or .profile == "moduleShadow"
        or .profile == "moduleHelper" or .profile == "moduleNoDone" or .profile == "moduleDeclaration" or .profile == "moduleCatch" or .profile == "moduleChain"
        or .profile == "moduleDeferredCycle" or .profile == "moduleDeferredCycleAsync"
        or .profile == "moduleDeferredAsync" or .profile == "moduleDeferredOrder" or .profile == "moduleDeferredSyntax"
        or .profile == "asyncSourceRefusal"
        or .profile == "asyncSourceIndirect"
        or .profile == "asyncSourceAwait" or .profile == "moduleSourceExport" or .profile == "moduleSourceRealm" or .profile == "moduleSourceRealmHelper"
        or .profile == "dynamicSourceObject" or .profile == "dynamicSourceObjectSloppy"
        or .profile == "dynamicInvoke" or .profile == "dynamicOptionOrder" or .profile == "dynamicLeaf" or .profile == "dynamicLeafSloppy"
        or .profile == "asyncDynamicOptionLoad" or .profile == "asyncDynamicOptionLoadSloppy"
        or .profile == "asyncDynamicArgument" or .profile == "asyncDynamicArgumentSloppy"
        or .profile == "moduleAsyncOrder" or .profile == "moduleAsyncKeys" or .profile == "moduleAsyncJSON" or .profile == "moduleAsyncSpace" or .profile == "asyncSpace" or .profile == "asyncSpaceStrict" or .profile == "asyncSpaceSloppy") then
      (.dependencies | type) == "array" and all(.dependencies[]; (.sha256 | test("^[a-f0-9]{64}$")))
    else .dependencies == null end)
  and .profiles.moduleLocal.files >= 4 and .moduleChecks == 556
  and .profiles.moduleNames.files >= 10 and .profiles.moduleNames.variants == .profiles.moduleNames.files
  and .profiles.moduleMeta.files >= 10 and .profiles.moduleMeta.variants == .profiles.moduleMeta.files
  and all(.proofs[], .differences.proofs[]; if (.profile == "moduleDeferred" or .profile == "moduleDeferredPrivate")
    then (.dependencies | length) == 2 and .modes == ["module"] else true end)
  and ([.differences.proofs[] | select(.profile == "dynamicDeferredDormant" and .dependencies == null)] | length) == 16
  and ([.differences.proofs[] | select(.profile == "dynamicDeferredClosure" and .dependencies == null)] | length) == 4
  and ([.differences.proofs[] | select(.profile == "dynamicDeferredLeaf" and (.dependencies | length) == 1 and .dependencies[0].specifier == "./empty_FIXTURE.js")] | length) == 18
  and ([.differences.proofs[] | select(.profile == "dynamicDeferredLeafSloppy" and (.dependencies | length) == 1 and .dependencies[0].specifier == "./empty_FIXTURE.js")] | length) == 4
  and ([.differences.proofs[] | select(.profile == "asyncDeferredAbrupt" and .dependencies == [])] | length) == 16
  and .profiles.moduleDeferredReject.files >= 2 and .profiles.moduleDeferredReject.variants == .profiles.moduleDeferredReject.files
  and ([.proofs[] | select(.profile == "moduleDeferredReject") | .dependencies | length] | sort) == [1,2]
  and .profiles.moduleDeferredThrow.files >= 1 and .profiles.moduleDeferredThrow.variants == .profiles.moduleDeferredThrow.files
  and ([.proofs[] | select(.profile == "moduleDeferredThrow") | .dependencies | length] | sort) == [1]
  and .profiles.moduleDeferredMissing.files >= 1 and .profiles.moduleDeferredMissing.variants == .profiles.moduleDeferredMissing.files
  and ([.proofs[] | select(.profile == "moduleDeferredMissing") | .dependencies | length] | sort) == [2]
  and .profiles.moduleDeferredJSON.files >= 1 and .profiles.moduleDeferredJSON.variants == .profiles.moduleDeferredJSON.files
  and ([.proofs[] | select(.profile == "moduleDeferredJSON") | .dependencies | length] | sort) == [1]
  and .profiles.moduleDeferredExotic.files >= 1 and .profiles.moduleDeferredExotic.variants == .profiles.moduleDeferredExotic.files
  and ([.proofs[] | select(.profile == "moduleDeferredExotic") | .dependencies | length] | sort) == [1]
  and .profiles.moduleDeferredTag.files >= 1 and .profiles.moduleDeferredTag.variants == .profiles.moduleDeferredTag.files
  and ([.proofs[] | select(.profile == "moduleDeferredTag") | .dependencies | length] | sort) == [1]
  and ([.differences.proofs[] | select(.profile == "moduleDeferredIdentity") | .dependencies | length] | sort) == [2]
  and .profiles.moduleDeferredCoordination.files >= 2 and .profiles.moduleDeferredCoordination.variants == .profiles.moduleDeferredCoordination.files
  and ([.proofs[] | select(.profile == "moduleDeferredCoordination") | .dependencies | length] | sort) == [3,4]
  and ([.differences.proofs[] | select(.profile == "moduleDeferredComponent") | .dependencies | length] | sort) == [7]
  and ([.differences.proofs[] | select(.profile == "moduleDeferredDelivery") | .dependencies | length] | sort) == [2,3,3,3,4]
  and .profiles.moduleText.files >= 5 and .profiles.moduleText.variants == .profiles.moduleText.files
  and ([.proofs[] | select(.profile == "moduleText") | .dependencies | length] | sort) == [0,1,1,1,1]
  and .profiles.moduleBytes.files >= 5 and .profiles.moduleBytes.variants == .profiles.moduleBytes.files
  and ([.proofs[] | select(.profile == "moduleBytes") | .dependencies | length] | sort) == [1,1,1,1,1]
  and .profiles.moduleSchedule.files >= 1 and .profiles.moduleSchedule.variants == .profiles.moduleSchedule.files
  and ([.proofs[] | select(.profile == "moduleSchedule") | .dependencies | length] | sort) == [4]
  and .profiles.moduleScheduleCycle.files >= 1 and .profiles.moduleScheduleCycle.variants == .profiles.moduleScheduleCycle.files
  and ([.proofs[] | select(.profile == "moduleScheduleCycle") | .dependencies | length] | sort) == [4]
  and .profiles.moduleCache.files >= 3 and .profiles.moduleCache.variants == .profiles.moduleCache.files
  and ([.proofs[] | select(.profile == "moduleCache") | .dependencies | length] | sort) == [1,3,3]
  and .profiles.moduleAwaitExports.files >= 1 and .profiles.moduleAwaitExports.variants == .profiles.moduleAwaitExports.files
  and ([.proofs[] | select(.profile == "moduleAwaitExports") | .dependencies | length] | sort) == [1]
  and .profiles.moduleThenExports.files >= 1 and .profiles.moduleThenExports.variants == .profiles.moduleThenExports.files
  and ([.proofs[] | select(.profile == "moduleThenExports") | .dependencies | length] | sort) == [1]
  and .profiles.moduleImportFailure.files >= 1 and .profiles.moduleImportFailure.variants == .profiles.moduleImportFailure.files
  and ([.proofs[] | select(.profile == "moduleImportFailure") | .dependencies | length] | sort) == [1]
  and .profiles.moduleImportCatch.files >= 1 and .profiles.moduleImportCatch.variants == .profiles.moduleImportCatch.files
  and ([.proofs[] | select(.profile == "moduleImportCatch") | .dependencies | length] | sort) == [0]
  and .profiles.moduleDfs.files >= 1 and .profiles.moduleDfs.variants == .profiles.moduleDfs.files
  and ([.proofs[] | select(.profile == "moduleDfs") | .dependencies | length] | sort) == [2]
  and .profiles.moduleOverlap.files >= 1 and .profiles.moduleOverlap.variants == .profiles.moduleOverlap.files
  and ([.proofs[] | select(.profile == "moduleOverlap") | .dependencies | length] | sort) == [6]
  and .profiles.moduleResourceScope.files >= 5 and .profiles.moduleResourceScope.variants == .profiles.moduleResourceScope.files
  and ([.proofs[] | select(.profile == "moduleResourceScope") | .dependencies | length] | sort) == [0,0,0,0,0]
  and .profiles.moduleResourceHook.files >= 3 and .profiles.moduleResourceHook.variants == .profiles.moduleResourceHook.files
  and ([.proofs[] | select(.profile == "moduleResourceHook") | .dependencies | length] | sort) == [0,0,0]
  and ([.differences.proofs[] | select(.profile == "moduleResourceHook") | .dependencies | length] | sort) == [1,1,1]
  and .profiles.moduleObject.files >= 3 and .profiles.moduleObject.variants == .profiles.moduleObject.files
  and ([.proofs[] | select(.profile == "moduleObject") | .dependencies | length] | sort) == [0,0,0]
  and .profiles.moduleShadow.files >= 4 and .profiles.moduleShadow.variants == .profiles.moduleShadow.files
  and ([.proofs[] | select(.profile == "moduleShadow") | .dependencies | length] | sort) == [1,1,1,1]
  and .profiles.moduleHelper.files >= 1 and .profiles.moduleHelper.variants == .profiles.moduleHelper.files
  and ([.proofs[] | select(.profile == "moduleHelper") | .dependencies | length] | sort) == [0]
  and .profiles.moduleNoDone.files >= 1 and .profiles.moduleNoDone.variants == .profiles.moduleNoDone.files
  and ([.proofs[] | select(.profile == "moduleNoDone") | .dependencies | length] | sort) == [0]
  and .profiles.moduleDeclaration.files >= 1 and .profiles.moduleDeclaration.variants == .profiles.moduleDeclaration.files
  and ([.proofs[] | select(.profile == "moduleDeclaration") | .dependencies | length] | sort) == [0]
  and .profiles.moduleCatch.files >= 1 and .profiles.moduleCatch.variants == .profiles.moduleCatch.files
  and ([.proofs[] | select(.profile == "moduleCatch") | .dependencies | length] | sort) == [0]
  and .profiles.moduleChain.files >= 1 and .profiles.moduleChain.variants == .profiles.moduleChain.files
  and ([.proofs[] | select(.profile == "moduleChain") | .dependencies | length] | sort) == [1]
  and .profiles.moduleDeferredCycle.files >= 4 and .profiles.moduleDeferredCycle.variants == .profiles.moduleDeferredCycle.files
  and .profiles.moduleDeferredCycleAsync.files >= 1 and .profiles.moduleDeferredCycleAsync.variants == .profiles.moduleDeferredCycleAsync.files
  and ([.proofs[] | select(.profile == "moduleDeferredCycle") | .dependencies | length] | sort) == [0,1,1,3]
  and all(.proofs[]; if .profile == "moduleDeferredCycleAsync" then (.dependencies|length) == 1 else true end)
  and .profiles.moduleDeferredAsync.files >= 4 and .profiles.moduleDeferredAsync.variants == .profiles.moduleDeferredAsync.files
  and .profiles.moduleDeferredOrder.files >= 3 and .profiles.moduleDeferredOrder.variants == .profiles.moduleDeferredOrder.files
  and .profiles.moduleDeferredSyntax.files >= 2 and .profiles.moduleDeferredSyntax.variants == .profiles.moduleDeferredSyntax.files
  and ([.proofs[] | select(.profile == "moduleDeferredAsync") | .dependencies | length] | sort) == [2,3,4,11]
  and ([.proofs[] | select(.profile == "moduleDeferredOrder") | .dependencies | length] | sort) == [3,4,5]
  and all(.proofs[]; if .profile == "moduleDeferredSyntax" then (.dependencies | length) == 1 else true end)
  and .profiles.moduleDeferred.files >= 67 and .profiles.moduleDeferred.variants == .profiles.moduleDeferred.files
  and ([.differences.proofs[] | select(.profile == "moduleDeferred")] | length) == 2
  and .profiles.moduleDeferredPrivate.files >= 1 and .profiles.moduleDeferredPrivate.variants == .profiles.moduleDeferredPrivate.files
  and .profiles.moduleSourceExport.files >= 2 and .profiles.moduleSourceExport.variants == .profiles.moduleSourceExport.files
  and .profiles.moduleSourceRealm.files >= 3 and .profiles.moduleSourceRealm.variants == .profiles.moduleSourceRealm.files
  and .profiles.moduleSourceRealmHelper.files >= 5 and .profiles.moduleSourceRealmHelper.variants == .profiles.moduleSourceRealmHelper.files
  and .profiles.moduleNamespace.files >= 32 and .profiles.moduleNamespace.variants == .profiles.moduleNamespace.files
  and .profiles.moduleGlobal.files >= 19 and .profiles.moduleGlobal.variants == .profiles.moduleGlobal.files
  and .profiles.moduleJSON.files >= 6 and .profiles.moduleJSON.variants == .profiles.moduleJSON.files
  and .profiles.moduleJSONProperty.files >= 3 and .profiles.moduleJSONProperty.variants == .profiles.moduleJSONProperty.files
  and .profiles.dynamicOptionAbrupt.files >= 2 and .profiles.dynamicOptionAbrupt.variants == 2 * .profiles.dynamicOptionAbrupt.files
  and .profiles.dynamicOptionOrder.files == 1 and .profiles.dynamicOptionOrder.variants == 2
  and .profiles.dynamicArgumentAbrupt.files == 1 and .profiles.dynamicArgumentAbrupt.variants == 2
  and .optionObservations == (.profiles.dynamicOptionAbrupt.variants + .profiles.dynamicOptionOrder.variants + .profiles.dynamicArgumentAbrupt.variants)
  and .profiles.asyncDynamicOptionFault.files >= 8 and .profiles.asyncDynamicOptionFault.variants == 2 * .profiles.asyncDynamicOptionFault.files
  and .profiles.dynamicDormant.files >= 40 and .profiles.dynamicDormant.variants == 2 * .profiles.dynamicDormant.files
  and .profiles.dynamicSourceDormant.files >= 16 and .profiles.dynamicSourceDormant.variants == 2 * .profiles.dynamicSourceDormant.files
  and .profiles.dynamicSourceClosure.files >= 4 and .profiles.dynamicSourceClosure.variants == 2 * .profiles.dynamicSourceClosure.files
  and .profiles.dynamicClosure.files >= 10 and .profiles.dynamicClosure.variants == 2 * .profiles.dynamicClosure.files
  and .profiles.dynamicSourceObject.files >= 18 and .profiles.dynamicSourceObject.variants == 2 * .profiles.dynamicSourceObject.files
  and .profiles.dynamicSourceObjectSloppy.files >= 4 and .profiles.dynamicSourceObjectSloppy.variants == .profiles.dynamicSourceObjectSloppy.files
  and .profiles.dynamicLeaf.files >= 27 and .profiles.dynamicLeaf.variants == 2 * .profiles.dynamicLeaf.files
  and .profiles.dynamicLeafSloppy.files >= 6 and .profiles.dynamicLeafSloppy.variants == .profiles.dynamicLeafSloppy.files
  and .profiles.asyncDynamicForAwait.files == 1 and .profiles.asyncDynamicForAwait.variants == 2
  and .profiles.asyncDynamicForAwaitGenerator.files == 1 and .profiles.asyncDynamicForAwaitGenerator.variants == 2
  and .profiles.asyncDynamicEval.files == 1 and .profiles.asyncDynamicEval.variants == 2
  and (.profiles | has("asyncDynamicCycle") | not)
  and .profiles.asyncDynamicThis.files == 1 and .profiles.asyncDynamicThis.variants == 2
  and .profiles.asyncDynamicUpdate.files == 1 and .profiles.asyncDynamicUpdate.variants == 2
  and .profiles.asyncDynamicIndirect.files == 1 and .profiles.asyncDynamicIndirect.variants == 2
  and .profiles.asyncDynamicCoerce.files == 1 and .profiles.asyncDynamicCoerce.variants == 2
  and .profiles.asyncDynamicErrored.files == 1 and .profiles.asyncDynamicErrored.variants == 2
  and .profiles.asyncDynamicYieldPair.files == 1 and .profiles.asyncDynamicYieldPair.variants == 2
  and .profiles.dynamicIntrinsic.files == 1 and .profiles.dynamicIntrinsic.variants == 2
  and .profiles.asyncDynamicOnce.files == 1 and .profiles.asyncDynamicOnce.variants == 2
  and .profiles.asyncDynamicOnceScript.files == 1 and .profiles.asyncDynamicOnceScript.variants == 2
  and .profiles.moduleAsyncDynamicOnce.files == 1 and .profiles.moduleAsyncDynamicOnce.variants == 1
  and .profiles.dynamicFresh.files == 1 and .profiles.dynamicFresh.variants == 2
  and .profiles.moduleAsyncReuse.files == 1 and .profiles.moduleAsyncReuse.variants == 1
  and .profiles.asyncDynamicReuse.files == 2 and .profiles.asyncDynamicReuse.variants == 4
  and .profiles.dynamicInvoke.files == 2 and .profiles.dynamicInvoke.variants == 4
  and .activeObservations == (.profiles.dynamicSourceObject.variants + .profiles.dynamicSourceObjectSloppy.variants
    + .profiles.dynamicLeaf.variants + .profiles.dynamicLeafSloppy.variants + .profiles.dynamicInvoke.variants + .profiles.dynamicFresh.variants + .profiles.dynamicIntrinsic.variants)
  and .dormantObservations == (.profiles.dynamicDormant.variants + .profiles.dynamicClosure.variants + .profiles.dynamicSourceDormant.variants + .profiles.dynamicSourceClosure.variants + .profiles.dynamicYieldStar.variants)
  and .profiles.moduleAsyncOrder.files >= 1 and .profiles.moduleAsyncOrder.variants == .profiles.moduleAsyncOrder.files
  and .profiles.moduleAsyncKeys.files >= 9 and .profiles.moduleAsyncKeys.variants == .profiles.moduleAsyncKeys.files
  and .profiles.moduleAsyncJSON.files >= 1 and .profiles.moduleAsyncJSON.variants == .profiles.moduleAsyncJSON.files
  and .profiles.moduleBindings.files >= 14 and .profiles.moduleBindings.variants == .profiles.moduleBindings.files
  and .profiles.moduleHashbang.files >= 1 and .profiles.moduleHashbang.variants == .profiles.moduleHashbang.files
  and .profiles.moduleLive.files >= 69 and .profiles.moduleLive.variants == .profiles.moduleLive.files
  and ([.differences.proofs[] | select(.profile == "moduleSourceExport" and (.dependencies|length) == 3)] | length) == 1
  and ([.differences.proofs[] | select(.profile == "moduleLive")] | length) == 4
  and ([.differences.proofs[] | select(.profile == "moduleNamespace")] | length) == 1
  and .profiles.moduleAsyncTicks.files >= 2 and .profiles.moduleAsyncTicks.variants == .profiles.moduleAsyncTicks.files
  and .profiles.moduleAsyncSpace.files >= 2 and .profiles.moduleAsyncSpace.variants == .profiles.moduleAsyncSpace.files
  and .profiles.asyncSpace.files >= 49 and .profiles.asyncSpace.variants == (2 * .profiles.asyncSpace.files)
  and .profiles.asyncSpaceSloppy.files >= 8 and .profiles.asyncSpaceSloppy.files == .profiles.asyncSpaceSloppy.variants
  and .profiles.asyncSpaceStrict.files >= 8 and .profiles.asyncSpaceStrict.files == .profiles.asyncSpaceStrict.variants;

def diagnosticTotals:
  .summary.pending["Proposal difference"] == 165
  and .summary.pending["Implementation-defined rendering"] == 42
  and .summary.pending["Switch completion"] == 2
  and .summary.pending["Global binding"] == 2
  and .summary.pending["Declaration completion"] == 32
  and .summary.pending["Enumeration order"] == 2
  and .summary.pending["Implementation-defined approximation"] == 29
  and .summary.pending["Relative time sign"] == 12
  and .summary.pending["Swallowed assertion"] == 1
  and .summary.pending["Host assumption"] == 122
  and .summary.pending["Edition difference"] == 83
  and .summary.pending["Unhandled rejection"] == 52;

# Keep the mode check executable on the small set of fixture reports.
# These are the exact alternatives permitted by the pinned source flags.
def diagnosticModes:
  all(.diagnostics.proofs[];
    .modes == (if .profile == "moduleOrderEdition" then ["module"]
      elif .profile == "classPrivateClosedStrict" or .profile == "typedImmutableSetStrict" or
          .profile == "arrayLocaleStrict" then ["strict"]
      elif .profile == "decoratorYield" or .profile == "annexDuplicate" or .profile == "annexScriptCompletion" or
          .profile == "annexGlobalCompletion" or .profile == "dynamicDiagnosticSloppy" or
          .profile == "typedImmutableSetSloppy" then ["sloppy"]
      else ["sloppy","strict"] end));

def modesAndDiagnostics:
  all(.proofs[];
    if .profile == "withMaskSloppy" or .profile == "asyncWithMaskSloppy" or
      .profile == "namedScopeSloppy" or .profile == "asyncNamedScopeSloppy" then .modes == ["sloppy"]
    elif .profile == "namedScopeStrict" or .profile == "asyncNamedScopeStrict" then .modes == ["strict"]
    elif .profile == "globalPrimitiveSloppy" then .modes == ["sloppy"]
    elif .profile == "globalIdentityStrict" or .profile == "globalPrimitiveStrict" then .modes == ["strict"]
    else true end)
  and all(.proofs[]; if .profile == "asyncSpaceSloppy" then .modes == ["sloppy"]
      elif .profile == "asyncSpaceStrict" then .modes == ["strict"]
      elif .profile == "asyncSpace" then .modes == ["sloppy","strict"] else true end)
  and .profiles.moduleAsyncThen.files >= 12 and .profiles.moduleAsyncThen.variants == .profiles.moduleAsyncThen.files
  and .profiles.asyncThen.files >= 90 and .profiles.asyncThen.variants >= 180
  and .profiles.asyncThenGlobal.files >= 18 and .profiles.asyncThenGlobal.variants >= 36
  and .profiles.moduleAsyncDynamic.files >= 16 and .profiles.moduleAsyncDynamic.variants == .profiles.moduleAsyncDynamic.files
  and .profiles.asyncDynamicOptionLoad.files >= 9 and .profiles.asyncDynamicOptionLoad.variants == 2 * .profiles.asyncDynamicOptionLoad.files
  and .profiles.asyncDynamicOptionLoadSloppy.files >= 1 and .profiles.asyncDynamicOptionLoadSloppy.variants == .profiles.asyncDynamicOptionLoadSloppy.files
  and .profiles.asyncDynamicArgument.files >= 22 and .profiles.asyncDynamicArgument.variants == 2 * .profiles.asyncDynamicArgument.files
  and .profiles.asyncDynamicArgumentSloppy.files >= 2 and .profiles.asyncDynamicArgumentSloppy.variants == .profiles.asyncDynamicArgumentSloppy.files
  and .profiles.asyncSourceRefusal.files >= 1 and .profiles.asyncSourceRefusal.variants == 2 * .profiles.asyncSourceRefusal.files
  and .profiles.asyncSourceIndirect.files >= 1 and .profiles.asyncSourceIndirect.variants == 2 * .profiles.asyncSourceIndirect.files
  and .profiles.asyncSourceAwait.files >= 1 and .profiles.asyncSourceAwait.variants == 2 * .profiles.asyncSourceAwait.files
  and .profiles.asyncSourceReject.files >= 48 and .profiles.asyncSourceReject.variants == 2 * .profiles.asyncSourceReject.files
  and .profiles.asyncDynamic.files >= 80 and .profiles.asyncDynamic.variants >= 160
  and .profiles.asyncMissing.files >= 16 and .profiles.asyncMissing.variants >= 32
  and .profiles.moduleAsyncTree.files >= 6 and .profiles.moduleAsyncTree.variants == .profiles.moduleAsyncTree.files
  and .profiles.moduleAsyncLoop.files >= 1 and .profiles.moduleAsyncLoop.variants == .profiles.moduleAsyncLoop.files
  and .profiles.moduleAsyncForOfUsingDraft.files >= 1 and .profiles.moduleAsyncForOfUsingDraft.variants == .profiles.moduleAsyncForOfUsingDraft.files
  and .profiles.moduleAsync.files >= 13 and .profiles.moduleAsync.variants == .profiles.moduleAsync.files
  and .summary.asyncVariants.modules == .asyncModuleObservations
  and .profiles.moduleAwait.files >= 204 and .profiles.moduleAwait.variants >= 204
  and all(.proofs[]; if .profile == "moduleLocal" or (.profile | startswith("moduleAsync")) or .profile == "moduleAwait" or .profile == "moduleJSON" or .profile == "moduleJSONProperty" or .profile == "moduleBindings" or .profile == "moduleHashbang" or .profile == "moduleLive" or .profile == "moduleGlobal" or .profile == "moduleNamespace" or .profile == "moduleMeta" or .profile == "moduleNames" then .modes == ["module"] else true end)
  and .profiles.moduleErrors.files == 205 and .moduleObservations == .summary.modes.module.proved
  and .summary.modes.module.required == 847
  and .summary.modes.module.proved >= 827
  and (.summary.moduleOutcomes | (map(.unchecked) | add) == 0 and (map(.unobserved) | add) == 0)
  and (.summary.moduleOutcomes | map(.matched) | add) == .moduleObservations
  and (.summary.moduleOutcomes | map(.disagreements) | add) ==
    ([.differences.proofs[] | select(.modes == ["module"])] | length)
  and (.summary.moduleOutcomes | map(.diagnostics) | add) ==
    ([.diagnostics.proofs[] | select(.modes == ["module"])] | length)
  and (.summary.moduleOutcomes | map(.matched + .disagreements + .diagnostics) | add) ==
    .summary.modes.module.required
  and .globals == (.realmNames | length) and .globals == 125
  and .timing.batches == ([.timingsMs | keys[] | select(test("^[0-9]+/batch-[0-9]+$"))] | length)
  and .timing.sum == (.replayMs + .differences.replayMs + .kernelOnly.replayMs + .diagnostics.replayMs)
  and (.summary.findings.files == ($findings[0] | length))
  and (.summary.findings.variants == ([.diagnostics.proofs[].modes | length] | add))
  and (([.diagnostics.proofs[] | {path,profile,sha256}] | sort_by(.path)) == ($findings[0] | sort_by(.path)))
  and ([.diagnostics.proofs[] | select(.profile == "dynamicDiagnostic")] | length) == 18
  and ([.diagnostics.proofs[] | select(.profile == "dynamicDiagnosticSloppy")] | length) == 4
  and ([.diagnostics.proofs[] | select(.profile == "classPrivateClosedStrict")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "regExpCaseRendering")] | length) == 4
  and ([.diagnostics.proofs[] | select(.profile == "regExpFactoryRendering")] | length) == 4
  and ([.diagnostics.proofs[] | select(.profile == "regExpLiteralRendering")] | length) == 8
  and ([.diagnostics.proofs[] | select(.profile == "regExpReplacementRendering")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "templateDisplay")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "regExpStatementRendering")] | length) == 6
  and ([.diagnostics.proofs[] | select(.profile == "arrowTemplate")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "asyncRendering")] | length) == 12
  and ([.diagnostics.proofs[] | select(.profile == "annexDuplicate")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "annexGlobalCompletion")] | length) == 8
  and ([.diagnostics.proofs[] | select(.profile == "annexScriptCompletion")] | length) == 24
  and ([.diagnostics.proofs[] | select(.profile == "blockSwitchResult")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "proxyEnumerate")] as $cases
    | ($cases | length) == 1 and ($cases | all(.modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$")))))
  and ([.diagnostics.proofs[] | select(.profile == "forInResize")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "mathApprox")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "powerBoundary")] | length) == 3
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalProperties")] as $cases
    | ($cases | length) == 9 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalSurface")] as $cases
    | ($cases | length) == 6 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalConstruct")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalValidation")] as $cases
    | ($cases | length) == 9 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalNoCoerce")] as $cases
    | ($cases | length) == 5 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalReceiver")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalFirst")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalSteps")] as $cases
    | ($cases | length) == 18 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalArrays")] as $cases
    | ($cases | length) == 8 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalGroups")] as $cases
    | ($cases | length) == 13 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalResult")] as $cases
    | ($cases | length) == 7 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalInterleave")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalClosing")] as $cases
    | ($cases | length) == 10 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalInherited")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalOrder")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalSkipped")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalCounts")] as $cases
    | ($cases | length) == 6 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalRetained")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalInfinite")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalReenter")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalPlain")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalPlainArray")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalForward")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorProposalExponent")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "iteratorPower")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "privateExponent")] as $exp
    | ($exp | length) == 2 and all($exp[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "sineAccuracyDiagnostic")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "intlMissing")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "dateClockPair")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "asyncAtomicPair")] as $pairs
    | ($pairs | length) == 4 and all($pairs[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "asyncAtomicLocation")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "asyncAtomicWake")] as $cases
    | ($cases | length) == 18 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "asyncAtomicPoll")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "asyncAtomicWoken")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedImmutableSetStrict")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedImmutableSetSloppy")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicBatch")] as $cases
    | ($cases | length) == 6 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicFifo")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "bufferLimit")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and checkedDiagnostic))
  and ([.diagnostics.proofs[] | select(.profile == "typedJoinFormat")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedLocaleResize")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedPowerLimit")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedSortCalls")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedSortDetach")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedSortAdjust")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySortAdjust")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayLocaleResize")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayLocaleElements")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayLocaleStrict")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayReserve")] as $cases
    | ($cases | length) == 10 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayHigh")] as $cases
    | ($cases | length) == 9 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayHighList")] as $cases
    | ($cases | length) == 6 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "decoratorYield")] as $cases
    | ($cases | length) == 6 and all($cases[]; .modes == ["sloppy"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlRelativePhrases")] as $cases
    | ($cases | length) == 12 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlCatalogEra")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlDurationPower")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "smInnerCaller")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "temporalWallLimit")] as $cases
    | ($cases | length) == 8 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlTemporalEraDifference")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlTemporalWallDifference")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlTemporalLimitDifference")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlTemporalWeekdayDifference")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlTemporalArabicDifference")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlNamedZoneAlias")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlClockAlias")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlZoneCase")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlCalendarFallback")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlCalendarExtra")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlHourDefault")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlCivilEra")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlLunarCompareDifference")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "functionNativeSpellings")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlNumberLimits")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "smTypedStable")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "smTypedPower")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "intlCanonicalPower")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "numericPower")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayViewConcat")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "numericRadix")] as $cases
    | ($cases | length) == 6 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "numericMixed")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySortAbort")] as $cases
    | ($cases | length) == 3 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySortAbortLog")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "numericUnitsRadix")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "smClassCallback")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "smClassNames")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySortPairCalls")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySortDelete")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayWithLimits")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySparseExit")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySparseProxy")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arraySparseSplice")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "arrayJoinNumbers")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "typedSetSameGrow")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicSuspend2023")] as $cases
    | ($cases | length) == 7 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicSuspend2023Worker")] as $cases
    | ($cases | length) == 7 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicWindow2023")] as $cases
    | ($cases | length) == 1 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicSleep2023")] as $cases
    | ($cases | length) == 18 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicTimeout2023")] as $cases
    | ($cases | length) == 5 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicWatch2023")] as $cases
    | ($cases | length) == 2 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "atomicSignal")] as $cases
    | ($cases | length) == 4 and all($cases[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "asyncAtomicRace")] as $races
    | ($races | length) == 2 and all($races[]; .modes == ["sloppy","strict"]
        and (.audit | keys | length) == 1 and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and ([.diagnostics.proofs[] | select(.profile == "temporalClock")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "asyncDynamicClock")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "iteratorDraftEffects")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "iteratorDraftGetter")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "iteratorDraftLimit")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "regExpPairEdition")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "regExpPairEditionArray")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "asyncChainRejected")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "arraySortShort")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "activationRejected")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "dynamicCoveredRejected")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "dynamicUnaryRejected")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "stringEdition")] | length) == 12
  and ([.diagnostics.proofs[] | select(.profile == "stringEditionArray")] | length) == 11
  and ([.diagnostics.proofs[] | select(.profile == "promiseTailRejected")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "promiseTailAsyncRejected")] | length) == 2
  and ([.diagnostics.proofs[] | select(.profile == "promiseIdentityRejected")] | length) == 1
  and ([.diagnostics.proofs[] | select(.profile == "promiseFlowRejected")] | length) == 18
  and .diagnostics.unobserved == 2
  and ([.diagnostics.proofs[] | select(.profile == "stringReplaceMath")] as $cases
    | ($cases | length) == 1 and all($cases[];
        .path == "test/staging/sm/String/replace-math.js" and .sha256 == "ce5bbdc257ea82270607f81e2edf3ff5d703f911e87aba06a8827aa69d952229"
        and .modes == ["sloppy","strict"] and (.audit | keys | length) == 1
        and (.audit | keys[0] | test("^Case[0-9]+[.]diagnostic$"))))
  and .diagnostics.observations + .diagnostics.unobserved == .summary.findings.variants
  and (.diagnostics.proofs | length) == .summary.findings.files
  and ([.diagnostics.proofs[] | select(.profile == "moduleOrderEdition")] | length) == 1
  and all(.diagnostics.proofs[];
    (if .profile == "moduleOrderEdition" then (.dependencies | length) == 5
      and all(.dependencies[]; (.sha256 | test("^[a-f0-9]{64}$")))
     elif .profile == "asyncDynamicClock" then
       (.path | endswith("/await-import-evaluation.js"))
       and (.dependencies | length) == 1 and .dependencies[0].specifier == "./await-import-evaluation_FIXTURE.js"
       and (.dependencies[0].sha256 | test("^[a-f0-9]{64}$"))
     elif .profile == "dynamicCoveredRejected" then
       (.path | endswith("/new-covered-expression-is-valid.js")) and .dependencies == []
     elif .profile == "dynamicUnaryRejected" then
       (.path | endswith("/assignment-expression/unary-expr.js")) and .dependencies == []
     elif (.profile | startswith("dynamicDiagnostic")) then
      (.dependencies | type) == "array"
      and (if (.path | endswith("-nested-imports.js")) then (.dependencies | length) == 1
        and .dependencies[0].specifier == "./empty_FIXTURE.js" and (.dependencies[0].sha256 | test("^[a-f0-9]{64}$"))
       else (.path | endswith("-empty-str-is-valid-assign-expr.js")) and .dependencies == [] end)
     else .dependencies == null end)
    and checkedDiagnostic)
  and (.summary.queue.native.files >= 111 and .summary.queue.native.variants >= 214)
  and .summary.queue.reactions == .summary.queue.native
  and (.summary.queue.returnProtocol.files >= 3 and .summary.queue.returnProtocol.variants >= 6)
  and ([.proofs[] | select(any(.audit | keys[]; endswith(".returnProtocol")))] as $returns
    | all($returns[]; .profile == "asyncGeneratorGetter")
    and .summary.queue.returnProtocol == {files: ($returns | length), variants: ([$returns[].modes | length] | add)})
  and (.summary.queue.diagnostics.files == 1 and .summary.queue.diagnostics.variants == 2)
  and ([.proofs[] | select(any(.audit | keys[]; endswith(".queue")))] as $queued
    | .summary.queue.native == {files: ($queued | length), variants: ([$queued[].modes | length] | add)})
  and ([.proofs[] | select(any(.audit | keys[]; endswith(".reactions")))] as $reacted
    | all($reacted[]; any(.audit | keys[]; endswith(".queue")))
    and .summary.queue.reactions == {files: ($reacted | length), variants: ([$reacted[].modes | length] | add)})
  and .timing.median <= .timing.p95 and .timing.p95 <= .timing.longest
  and .timing.throughput > 0
  and (if .usage then
    (.usage.commands | keys) == (.timingsMs | keys)
    and .timing.usage.peakRssBytes == ([.usage.commands[].rssBytes] | max)
    and .timing.usage.p95BatchRssBytes > 0
    and .timing.usage.p95BatchRssBytes <= .timing.usage.maxBatchRssBytes
    and .timing.usage.maxBatchRssBytes <= .timing.usage.peakRssBytes
    and .timing.usage.batchCpuMs >= 0
  else .timing.usage == null end);

def comparisonsAndAudits:
  .summary.composition.profiles as $registry |
  all(.proofs[] | select(.profile == "runtime" or .profile == "moduleRuntime" or .profile == "resolution");
    failedExecution($registry))
  and .foldVersions == {"primary":"v25.2.1","secondary":"v26.15.1","observations":16,"primaryDifferences":4}
  and .deferredKeys == {runtime:"v26.15.1", flag:"--js-defer-import-eval", reads:6, differences:6, evaluations:1}
  and .assignmentChecks == 15702 and .entryCloseChecks == 12 and .primitiveSetChecks == 8 and .resizeJoinChecks == 6 and .dateClockChecks == 14 and .flagOrderChecks == 4 and .indexedGroupChecks == 4 and .proxyChecks == 69
  and (.differences.proofs | length) == .summary.divergences.files
  and .differences.observations == .summary.divergences.variants
  and ([.differences.proofs[] | select(.profile == "withCapture")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "withTyped")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "compoundAccess")] | length) == 14
  and ([.differences.proofs[] | select(.profile == "updateAccess")] | length) == 4
  and ([.differences.proofs[] | select(.profile == "propertyEscapes")] | length) == 79
  and ($registry | has("evalPreflight"))
  and pairedDifferences($registry; "evalPreflight"; ["sloppy","strict"])
  and ($registry | has("evalPreflightSloppy"))
  and pairedDifferences($registry; "evalPreflightSloppy"; ["sloppy"])
  and ([.differences.proofs[] | select(.profile == "evalSpread")] as $spread
    | ($spread | length) == 1 and $spread[0].path == "test/language/expressions/call/eval-spread.js"
      and $spread[0].modes == ["sloppy","strict"])
  and ([.differences.proofs[] | select(.profile == "annexNested" and .modes == ["sloppy"])] | length) == 1
  and .withResizeChecks == 4
  and ([.differences.proofs[] | select(.profile == "atomicCaptured")] | length) == 5
  and ([.differences.proofs[] | select(.profile == "atomicCapturedDetach")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "atomicRevalidate")] | length) == 9
  and ([.differences.proofs[] | select(.profile == "typedWithResize")] | length) == 3
  and ($registry | has("typedSpeciesRegionArgs"))
  and pairedDifferences($registry; "typedSpeciesRegionArgs"; ["sloppy","strict"])
  and ([.differences.proofs[] | select(.profile == "tailPositionStrict")] | length) == 26
  and ([.differences.proofs[] | select(.profile == "callTailStrict")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "callTailSloppy")] | length) == 4
  and pairedDifferences($registry; "templateTailStrict"; ["strict"])
  and ([.differences.proofs[] | select(.profile == "methodConstructors") | .path] ==
    ["test/built-ins/Math/sumPrecise/not-a-constructor.js"])
  and ([.differences.proofs[] | select(.profile == "editionMetadata")] | length) == 3
  and ([.differences.proofs[] | select(.profile == "intlRegion")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "intlCatalogDisplay")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "intlCatalogDisplayCollation")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "intlTagAliasYes" and .modes == ["sloppy","strict"]) | [.path,.sha256]]) ==
    [["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-yes-to-true.js","1eb41a2cd01b1a3779c65d946ab2f6efe352abafa4331e585e8c80a07bfbc696"]]
  and ([.differences.proofs[] | select(.profile == "intlDurationMixed" and .modes == ["sloppy","strict"]) | [.path,.sha256]]) ==
    [["test/intl402/DurationFormat/prototype/format/duration-out-of-range-4.js","5788e24e5e270a3dc009d5487e0bb3604ee3cfb62da66630b4cf6bebcad2a5f5"]]
  and ([.differences.proofs[] | select(.profile == "intlPluralBigIntDifference") | .path] | sort) ==
    ["test/intl402/PluralRules/prototype/select/bigint.js","test/intl402/PluralRules/prototype/selectRange/bigint.js"]
  and ([.differences.proofs[] | select(.profile == "intlPluralDecimalDifference") | .path] | sort) ==
    ["test/intl402/PluralRules/prototype/select/string-rounding-mode.js"]
  and ([.differences.proofs[] | select(.profile == "intlLocaleDirectionDifference") | .path] | sort) ==
    ["test/intl402/Locale/prototype/getTextInfo/language-subtag-with-more-than-three-letters.js","test/intl402/Locale/prototype/getTextInfo/script-metadata-rtl-is-unknown.js","test/intl402/Locale/prototype/getTextInfo/script-metadata-unlisted-language-script-is-rtl.js","test/intl402/Locale/prototype/getTextInfo/script-subtag-missing.js","test/intl402/Locale/prototype/getTextInfo/script-unregistered-or-privateuse.js"]
  and ([.differences.proofs[] | select(.profile == "intlLocaleNumeralsDifference") | .path] | sort) ==
    ["test/intl402/Locale/prototype/getNumberingSystems/selected-outputs.js"]
  and ([.differences.proofs[] | select(.profile == "intlLocaleLookupResolve") | .path] | sort) ==
    ["test/intl402/Locale/prototype/getCollations/collations-supported-by-collator.js"]
  and ([.differences.proofs[] | select(.profile == "intlCaseList") | .path] | sort) ==
    ["test/intl402/String/prototype/toLocaleLowerCase/validates-all-locale-identifiers.js","test/intl402/String/prototype/toLocaleUpperCase/validates-all-locale-identifiers.js"]
  and ([.differences.proofs[] | select(.profile == "smTypedFixed") |
    select(.modes == ["sloppy","strict"] and sourceEvidence($registry)) | [.path,.sha256]] | sort) ==
    [["test/staging/sm/TypedArray/test-integrity-level.js","c12cf18fed97b6c830dbcd2faac4601549d82d9c067f8be0f4b178be4867177a"]]
  and ([.differences.proofs[] | select(.profile == "smTypedFixedDetach") |
    select(.modes == ["sloppy","strict"] and sourceEvidence($registry)) | [.path,.sha256]] | sort) ==
    [["test/staging/sm/TypedArray/test-integrity-level-detached.js","8b2ed79e5a9465c88c970f79a79bc6f3c553995f2100eea8bceb7d1171f1c0af"]]
  and ([.differences.proofs[] | select(.profile == "smTypedSeal") |
    select(.modes == ["strict"] and sourceEvidence($registry)) | [.path,.sha256]] | sort) ==
    [["test/staging/sm/TypedArray/seal-and-freeze.js","fc1c857e81d7704a428ce5852b18c5f573d982448f7d3a8e7ce2b794e19becfb"]]
  and ([.differences.proofs[] | select(.profile == "intlNamedZoneDifference" and .modes == ["sloppy","strict"] and sourceEvidence($registry)) | [.path,.sha256]]) ==
    [["test/intl402/DateTimeFormat/timezone-legacy-non-iana.js","f60559ed86015c8cdb16875d41a43789cb29bf3c263b8af4f9835972a3b882fe"]]
  and ([.differences.proofs[] | select(.profile == "intlDurationSplit" and .modes == ["sloppy","strict"]) | [.path,.sha256]]) ==
    [["test/intl402/DurationFormat/prototype/format/duration-out-of-range-3.js","f7118abbb3a8718adbf473ef2ce373d04da10542dabdb81668e70e2663657656"]]
  and ([.differences.proofs[] | select(.profile == "intlDurationPrecision" and .modes == ["sloppy","strict"]) | [.path,.sha256]]) ==
    [["test/intl402/DurationFormat/prototype/format/precision-exact-mathematical-values.js","f3e3768d7b860cbee4215ec15364206ed0b953855a60be1bdf57747df4006f80"]]
  and ([.differences.proofs[] | select(.profile == "intlDurationSeparator" and .modes == ["sloppy","strict"]) | [.path,.sha256]]) ==
    [["test/intl402/DurationFormat/prototype/format/digital-style-with-hours-display-auto-with-zero-hour.js","5fcdbe06cd4dadf1777971572cbaed86c1f09fe7151193aacadf1c38dd0a30a7"]]
  and ([.differences.proofs[] | select(.profile == "intlDateOffsetDifference" and .modes == ["sloppy","strict"]) | [.path,.sha256]]) ==
    [["test/intl402/DateTimeFormat/offset-timezone-no-unicode-minus-sign.js","87bef3505e0fb3f739f9d5a12b6d8058841c03df11879942f43d18d859eaf0ba"]]
  and ([.differences.proofs[] | select(.profile == "intlUnicodeKeysDifference" and .modes == ["sloppy","strict"]) | .path]) ==
    ["test/intl402/Locale/constructor-unicode-extension-uvalue-yes.js"]
  and ([.differences.proofs[] | select(.profile == "intlKeywordDifference" and .modes == ["sloppy","strict"]) | .path] | sort) ==
    ["test/intl402/Locale/prototype/calendar/canonicalize-case.js","test/intl402/Locale/prototype/collation/canonicalize-case.js","test/intl402/Locale/prototype/getCollations/preferred-from-unicode-extension-true-empty.js","test/intl402/Locale/prototype/getNumberingSystems/preferred-from-unicode-extension-true-empty.js","test/intl402/Locale/prototype/numberingSystem/canonicalize-case.js"]
  and ([.differences.proofs[] | select(.profile == "intlCatalogDisplayZone")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "intlFirstDay")] | length) == 3
  and ([.differences.proofs[] | select(.profile == "intlBrand")] | length) == 1
  and ([.differences.proofs[] | select(.profile == "intlGetter")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "regExpSetFold")] | length) == 4
  and ([.differences.proofs[] | select(.profile == "decoratorGroup")] | length) == 8
  and ([.differences.proofs[] | select(.profile == "decoratorElement")] | length) == 4
  and ([.differences.proofs[] | select(.profile == "decoratorPrivate")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "decoratorAccessor")] | length) == 2
  and ([.differences.proofs[] | select(.profile == "unicodeDeclarations")] | length) == 8
  and ([.differences.proofs[] | select(.profile == "classElements")] | length) == 20
  and ([.differences.proofs[] | select(.profile == "arrayConcat")] | length) == 1
  and (.summary.composition.profiles as $flow | all(.differences.proofs[];
    (if (.profile == "imports" or .profile == "iterations" or .profile == "resourceErrors") then
       stopsBeforeEntry
     elif (.profile == "moduleLive" or .profile == "moduleNamespace" or .profile == "moduleDeferred") then
       .modes == ["module"] and (.profile as $key | $flow | has($key)) and sourceEvidence($flow)
     elif (.profile == "moduleSourceExport" or .profile == "moduleDeferredIdentity"
           or .profile == "moduleDeferredComponent" or .profile == "moduleDeferredDelivery"
           or .profile == "moduleResourceHook") then
       .modes == ["module"] and sourceEvidence($flow)
     elif (.profile == "decoratorGroup" or .profile == "decoratorElement" or .profile == "decoratorPrivate" or .profile == "decoratorAccessor" or
         .profile == "evalPreflight" or .profile == "editionMetadata" or .profile == "methodConstructors" or .profile == "intlGetter" or .profile == "intlBrand" or .profile == "intlRegion" or .profile == "intlCatalogDisplay" or .profile == "intlCatalogDisplayCollation" or .profile == "intlCatalogDisplayZone" or .profile == "intlKeywordDifference" or .profile == "intlTagAliasYes" or .profile == "intlDurationMixed" or .profile == "intlNamedZoneDifference" or .profile == "intlDurationSplit" or .profile == "intlDurationPrecision" or .profile == "intlDurationSeparator" or .profile == "intlDateOffsetDifference" or .profile == "intlUnicodeKeysDifference" or .profile == "intlFirstDay" or .profile == "regExpSetFold" or .profile == "classElements" or .profile == "arrayConcat" or .profile == "unicodeDeclarations" or
         .profile == "smSuperOrder" or .profile == "smSuperSequence" or .profile == "classLabels" or .profile == "globalBridge" or .profile == "iteratorResume" or .profile == "iteratorConcatSteps" or .profile == "temporalTimeDesignatorHelper" or .profile == "intlFallbackRealm" or .profile == "temporalRejectText" or .profile == "temporalRejectStrings" or .profile == "temporalRejectHelper" or .profile == "temporalCalendarFallback" or .profile == "temporalISOResolution" or .profile == "functionClassThrowRealm" or .profile == "temporalEraValidation" or .profile == "temporalDurationLimit" or .profile == "dateMutation" or .profile == "annexDateHook" or .profile == "deleteReference" or .profile == "compoundAccess" or .profile == "updateAccess" or .profile == "propertyEscapes" or
         .profile == "dynamicDeferredDormant" or .profile == "dynamicDeferredClosure" or .profile == "dynamicDeferredLeaf" or .profile == "asyncDeferredAbrupt" or
         .profile == "mathSum" or
         .profile == "regExpBufferForms" or
         .profile == "regExpBufferStart" or
         .profile == "regExpBufferEnd" or
         .profile == "regExpBufferFinal" or
         .profile == "regExpLegacyForeign" or
         .profile == "regExpLegacyDerived" or
         .profile == "regExpLegacyDescriptor" or
         .profile == "regExpLegacyDirect" or
         .profile == "regExpLegacyCompileForeign" or
         .profile == "regExpLegacyCompileDerived" or
         .profile == "intlPluralBigIntDifference" or
         .profile == "intlPluralDecimalDifference" or
         .profile == "intlLocaleDirectionDifference" or
         .profile == "intlLocaleNumeralsDifference" or
         .profile == "intlLocaleLookupResolve" or
         .profile == "intlCaseList" or
         .profile == "smTypedFixed" or .profile == "smTypedFixedDetach" or
         .profile == "mathSumIterator" or
         .profile == "stackAccessGet" or
         .profile == "stackAccessGetCtor" or
         .profile == "stackAccessSet" or
         .profile == "stackAccessSetCtor" or
         .profile == "stackAccessOwn" or
         .profile == "stackAccessNames" or
         .profile == "stackAccessProperty" or
         .profile == "stackAccessNative" or
         .profile == "stackAccessForeign" or
         .profile == "stackAccessPlain" or
         .profile == "stackAccessProxy" or
         .profile == "stackAccessGuard" or
         .profile == "stackAccessData" or
         .profile == "stackAccessOther" or
         .profile == "stackAccessBorrow" or
         .profile == "stackAccessDelete" or
         .profile == "stackAccessAssign" or
         .profile == "stackAccessTable" or
         .profile == "stackAccessFailure" or
         .profile == "stackAccessAround" or
         .profile == "stackAccessPair" or
         .profile == "mathSumClose" or
         .profile == "throwType" or .profile == "throwTypeHelper" or .profile == "typedSpeciesRegionArgs" or .profile == "typedWithResize" or .profile == "atomicRevalidate" or .profile == "shadowGlobalsOrdinary" or .profile == "shadowExport" or .profile == "usingConstantAsync" or .profile == "asyncDisposeReturn" or .profile == "typedImmutableUint8" or .profile == "uint8Limit" or .profile == "bufferSlice" or .profile == "atomicLockFree" or .profile == "atomicCaptured" or .profile == "atomicCapturedDetach" or .profile == "evalSpread") then
       .modes == ["sloppy","strict"] and sourceEvidence($flow)
     elif (.profile == "callTailStrict" or .profile == "tailPositionStrict"
           or .profile == "smTypedSeal" or .profile == "templateTailStrict") then
       .modes == ["strict"] and sourceEvidence($flow)
     elif (.profile == "asyncEvalParams" or .profile == "generatorEvalParams") then
       .modes == ["sloppy"] and (.profile as $key | $flow | has($key)) and sourceEvidence($flow)
     elif (.profile == "dynamicDeferredLeafSloppy" or .profile == "callTailSloppy" or .profile == "evalPreflightSloppy" or .profile == "withCapture" or .profile == "withTyped" or .profile == "assignmentEnv" or .profile == "compoundEnv" or .profile == "updateEnv"
           or .profile == "syncEvalParams" or .profile == "proxyWith" or .profile == "proxyWithLog"
           or .profile == "annexNested") then
       .modes == ["sloppy"] and sourceEvidence($flow)
     elif .profile == "runtime" then .modes == ["strict"] and failedExecution($flow)
     elif .profile == "resolution" then .modes == ["module"] and failedExecution($flow)
     else false end)
    or error("unexpected disagreement audit for " + .profile + " in " + .path)))
  and all(.profiles[]; .files > 0 and .variants >= .files and .replayMs >= 0)
  and ([.profiles[].files] | add) == .summary.totals.proved
  and ([.profiles[].variants] | add) == .observations
  and .numberChecks == 10544
  and .objectChecks.matches == 3543
  and .objectChecks.mutations == 1293 and .objectChecks.throws == 792
  and .objectChecks.test262.revision == .summary.revision
  and .objectChecks.test262.files == 19 and .objectChecks.test262.comparisons == 64
  and all(.audit[], .proofs[].audit[], .differences.proofs[].audit[], .kernelOnly.proofs[].audit[], .diagnostics.proofs[].audit[]; . == [] or . == ["propext"])
  and all(.proofs[]; (.audit | length) >= 1)
  and all(.timingsMs[]; . >= 0);

(summaryAndTools or error("Test262 coverage gate failed in summaryAndTools"))
and (syntaxAndObjects or error("Test262 coverage gate failed in syntaxAndObjects"))
and (referencesAndGenerators or error("Test262 coverage gate failed in referencesAndGenerators"))
and (intrinsicsAndCalendars or error("Test262 coverage gate failed in intrinsicsAndCalendars"))
and (classesAndIterators or error("Test262 coverage gate failed in classesAndIterators"))
and (regularExpressionsAndScopes or error("Test262 coverage gate failed in regularExpressionsAndScopes"))
and (functionsAndEnvironments or error("Test262 coverage gate failed in functionsAndEnvironments"))
and (arraysAndResources or error("Test262 coverage gate failed in arraysAndResources"))
and (callbacksAndDescriptors or error("Test262 coverage gate failed in callbacksAndDescriptors"))
and (typedArraysAndOperators or error("Test262 coverage gate failed in typedArraysAndOperators"))
and (textAndBuiltins or error("Test262 coverage gate failed in textAndBuiltins"))
and (arraysAndModules or error("Test262 coverage gate failed in arraysAndModules"))
and (diagnosticTotals or error("Test262 coverage gate failed in diagnosticTotals"))
and (diagnosticModes or error("Test262 coverage gate failed in diagnosticModes"))
and (modesAndDiagnostics or error("Test262 coverage gate failed in modesAndDiagnostics"))
and (comparisonsAndAudits or error("Test262 coverage gate failed in comparisonsAndAudits"))
