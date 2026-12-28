import Test262Properties

/-! ECMA-402 (2026), §§8 and 10–19. Generated from https://tc39.es/ecma402/2026/
by test262/intl-api.mjs. Arity counts parameters before the first optional
argument. Keep constructors, callable methods and accessor slots separate. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.IntlAPI
open Properties

def constructors : Table := [
    ⟨["Intl"],"Collator","Collator",0⟩,
    ⟨["Intl"],"DateTimeFormat","DateTimeFormat",0⟩,
    ⟨["Intl"],"DisplayNames","DisplayNames",2⟩,
    ⟨["Intl"],"DurationFormat","DurationFormat",0⟩,
    ⟨["Intl"],"ListFormat","ListFormat",0⟩,
    ⟨["Intl"],"Locale","Locale",1⟩,
    ⟨["Intl"],"NumberFormat","NumberFormat",0⟩,
    ⟨["Intl"],"PluralRules","PluralRules",0⟩,
    ⟨["Intl"],"RelativeTimeFormat","RelativeTimeFormat",0⟩,
    ⟨["Intl"],"Segmenter","Segmenter",0⟩]

def methods : String → Table
  | "" => [
    ⟨["Intl"],"getCanonicalLocales","getCanonicalLocales",1⟩,
    ⟨["Intl"],"supportedValuesOf","supportedValuesOf",1⟩]
  | "Collator" => [
    ⟨["Intl","Collator"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","Collator","prototype"],"resolvedOptions","resolvedOptions",0⟩]
  | "DateTimeFormat" => [
    ⟨["Intl","DateTimeFormat"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","DateTimeFormat","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","DateTimeFormat","prototype"],"formatRange","formatRange",2⟩,
    ⟨["Intl","DateTimeFormat","prototype"],"formatRangeToParts","formatRangeToParts",2⟩,
    ⟨["Intl","DateTimeFormat","prototype"],"formatToParts","formatToParts",1⟩]
  | "DisplayNames" => [
    ⟨["Intl","DisplayNames"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","DisplayNames","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","DisplayNames","prototype"],"of","of",1⟩]
  | "DurationFormat" => [
    ⟨["Intl","DurationFormat"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","DurationFormat","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","DurationFormat","prototype"],"format","format",1⟩,
    ⟨["Intl","DurationFormat","prototype"],"formatToParts","formatToParts",1⟩]
  | "ListFormat" => [
    ⟨["Intl","ListFormat"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","ListFormat","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","ListFormat","prototype"],"format","format",1⟩,
    ⟨["Intl","ListFormat","prototype"],"formatToParts","formatToParts",1⟩]
  | "Locale" => [
    ⟨["Intl","Locale","prototype"],"maximize","maximize",0⟩,
    ⟨["Intl","Locale","prototype"],"minimize","minimize",0⟩,
    ⟨["Intl","Locale","prototype"],"toString","toString",0⟩,
    ⟨["Intl","Locale","prototype"],"getCalendars","getCalendars",0⟩,
    ⟨["Intl","Locale","prototype"],"getCollations","getCollations",0⟩,
    ⟨["Intl","Locale","prototype"],"getHourCycles","getHourCycles",0⟩,
    ⟨["Intl","Locale","prototype"],"getNumberingSystems","getNumberingSystems",0⟩,
    ⟨["Intl","Locale","prototype"],"getTimeZones","getTimeZones",0⟩,
    ⟨["Intl","Locale","prototype"],"getTextInfo","getTextInfo",0⟩,
    ⟨["Intl","Locale","prototype"],"getWeekInfo","getWeekInfo",0⟩]
  | "NumberFormat" => [
    ⟨["Intl","NumberFormat"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","NumberFormat","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","NumberFormat","prototype"],"formatRange","formatRange",2⟩,
    ⟨["Intl","NumberFormat","prototype"],"formatRangeToParts","formatRangeToParts",2⟩,
    ⟨["Intl","NumberFormat","prototype"],"formatToParts","formatToParts",1⟩]
  | "PluralRules" => [
    ⟨["Intl","PluralRules"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","PluralRules","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","PluralRules","prototype"],"select","select",1⟩,
    ⟨["Intl","PluralRules","prototype"],"selectRange","selectRange",2⟩]
  | "RelativeTimeFormat" => [
    ⟨["Intl","RelativeTimeFormat"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","RelativeTimeFormat","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","RelativeTimeFormat","prototype"],"format","format",2⟩,
    ⟨["Intl","RelativeTimeFormat","prototype"],"formatToParts","formatToParts",2⟩]
  | "Segmenter" => [
    ⟨["Intl","Segmenter"],"supportedLocalesOf","supportedLocalesOf",1⟩,
    ⟨["Intl","Segmenter","prototype"],"resolvedOptions","resolvedOptions",0⟩,
    ⟨["Intl","Segmenter","prototype"],"segment","segment",1⟩]
  | _ => []

def getters : String → List String
  | "Collator" => ["compare"]
  | "DateTimeFormat" => ["format"]
  | "Locale" => ["baseName","calendar","caseFirst","collation","firstDayOfWeek","hourCycle","language","numberingSystem","numeric","region","script","variants"]
  | "NumberFormat" => ["format"]
  | _ => []

-- These entries require the original receiver before coercing arguments.
def immediate : String → List String
  | "Collator" => ["resolvedOptions","compare"]
  | "DateTimeFormat" => ["formatRange","formatRangeToParts","formatToParts"]
  | "DisplayNames" => ["resolvedOptions","of"]
  | "DurationFormat" => ["resolvedOptions","format","formatToParts"]
  | "ListFormat" => ["resolvedOptions","format","formatToParts"]
  | "Locale" => ["baseName","calendar","caseFirst","collation","firstDayOfWeek","hourCycle","language","maximize","minimize","numberingSystem","numeric","region","script","toString","getCalendars","getCollations","getHourCycles","getNumberingSystems","getTimeZones","getTextInfo","getWeekInfo","variants"]
  | "NumberFormat" => ["formatRange","formatRangeToParts","formatToParts"]
  | "PluralRules" => ["resolvedOptions","select","selectRange"]
  | "RelativeTimeFormat" => ["resolvedOptions","format","formatToParts"]
  | "Segmenter" => ["resolvedOptions","segment"]
  | _ => []

end JsProof.Test262.IntlAPI
