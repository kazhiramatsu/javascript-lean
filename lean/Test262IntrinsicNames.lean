import Test262DescriptorSyntax

/-! String properties whose intrinsic definitions are outside the
general field model. The harness checks the whole inventory in a fresh
realm. Partition on the first UTF-16 unit to keep all probes bounded. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DescriptorScripts

def reserved : Nat → List String
  | 95 => ["__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__",
      "__proto__"]
  | 97 => ["anchor", "at"]
  | 98 => ["big", "blink", "bold"]
  | 99 => ["charAt", "charCodeAt", "codePointAt", "compile", "concat", "constructor", "copyWithin"]
  | 100 => ["dotAll"]
  | 101 => ["endsWith", "entries", "every", "exec"]
  | 102 => ["fill", "filter", "find", "findIndex", "findLast", "findLastIndex", "fixed", "flags",
      "flat", "flatMap", "fontcolor", "fontsize", "forEach"]
  | 103 => ["getDate", "getDay", "getFullYear", "getHours", "getMilliseconds", "getMinutes",
      "getMonth", "getSeconds", "getTime", "getTimezoneOffset", "getUTCDate", "getUTCDay",
      "getUTCFullYear", "getUTCHours", "getUTCMilliseconds", "getUTCMinutes", "getUTCMonth",
      "getUTCSeconds", "getYear", "global"]
  | 104 => ["hasIndices", "hasOwnProperty"]
  | 105 => ["ignoreCase", "includes", "indexOf", "isPrototypeOf", "isWellFormed", "italics"]
  | 106 => ["join"]
  | 107 => ["keys"]
  | 108 => ["lastIndex", "lastIndexOf", "length", "link", "localeCompare"]
  | 109 => ["map", "match", "matchAll", "message", "multiline"]
  | 110 => ["name", "normalize"]
  | 112 => ["padEnd", "padStart", "pop", "propertyIsEnumerable", "push"]
  | 114 => ["reduce", "reduceRight", "repeat", "replace", "replaceAll", "reverse"]
  | 115 => ["search", "setDate", "setFullYear", "setHours", "setMilliseconds", "setMinutes",
      "setMonth", "setSeconds", "setTime", "setUTCDate", "setUTCFullYear", "setUTCHours",
      "setUTCMilliseconds", "setUTCMinutes", "setUTCMonth", "setUTCSeconds", "setYear", "shift",
      "slice", "small", "some", "sort", "source", "splice", "split", "stack", "startsWith",
      "sticky", "strike", "sub", "substr", "substring", "sup"]
  | 116 => ["test", "toDateString", "toExponential", "toFixed", "toGMTString", "toISOString",
      "toJSON", "toLocaleDateString", "toLocaleLowerCase", "toLocaleString", "toLocaleTimeString",
      "toLocaleUpperCase", "toLowerCase", "toPrecision", "toReversed", "toSorted", "toSpliced",
      "toString", "toTimeString", "toUTCString", "toUpperCase", "toWellFormed", "trim", "trimEnd",
      "trimLeft", "trimRight", "trimStart"]
  | 117 => ["unicode", "unicodeSets", "unshift"]
  | 118 => ["valueOf", "values"]
  | 119 => ["with"]
  | _ => []

def freshField (s : Values.Text) : Bool :=
  match s with
  | [] => true
  | c :: rest => !(reserved c).any (fun name => c :: rest == Assignments.ascii name)

private theorem found {names : List String} {name : String}
    (p : String → Bool) (yes : p name = true) (known : name ∈ names) :
    names.any p = true := by
  induction known with
  | head => rw [List.any_cons,yes]; rfl
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

private theorem sameUnits (s : Values.Text) : (s == s) = true := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    change ((x == x) && (xs == xs)) = true
    rw [show (x == x) = true from Nat.beq_refl _,ih]
    rfl

theorem reserved_excluded {c : Nat} {rest : Values.Text} {name : String}
    (known : name ∈ reserved c) (spell : c :: rest = Assignments.ascii name) :
    freshField (c :: rest) = false := by
  have hit : (reserved c).any (fun s => c :: rest == Assignments.ascii s) = true :=
    found (fun s => c :: rest == Assignments.ascii s) (by rw [← spell]; exact sameUnits _) known
  rw [freshField,hit]
  rfl

end JsProof.Test262.DescriptorScripts
