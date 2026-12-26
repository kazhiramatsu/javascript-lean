import Test262Properties

/-! ECMA-262, 16th edition, §§18 and 20–28. These are initial intrinsic
signatures, independent of the test corpus and of engine observations.
See test262/derive.mjs. The small Reflect table lives in Test262Properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Properties

private def named (owner : List String) (arity : Nat) (keys : List String) : Table :=
  keys.map fun key => ⟨owner, key, key, arity⟩

def standard : String → Table
  | "Object" =>
    named ["Object"] 1 ["entries", "freeze", "fromEntries", "getOwnPropertyDescriptors"] ++
    named ["Object"] 1 ["getOwnPropertyNames", "getOwnPropertySymbols", "getPrototypeOf", "isExtensible"] ++
    named ["Object"] 1 ["isFrozen", "isSealed", "keys", "preventExtensions"] ++
    named ["Object"] 1 ["seal", "values"] ++
    named ["Object"] 2 ["assign", "create", "defineProperties", "getOwnPropertyDescriptor"] ++
    named ["Object"] 2 ["groupBy", "hasOwn", "is", "setPrototypeOf"] ++
    named ["Object"] 3 ["defineProperty"] ++
    named ["Object", "prototype"] 0 ["toLocaleString", "toString", "valueOf"] ++
    named ["Object", "prototype"] 1 ["hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable"]
  | "Function" =>
    named ["Function", "prototype"] 0 ["toString"] ++
    named ["Function", "prototype"] 1 ["bind", "call"] ++
    named ["Function", "prototype"] 2 ["apply"]
  | "Boolean" =>
    named ["Boolean", "prototype"] 0 ["toString", "valueOf"]
  | "Symbol" =>
    named ["Symbol"] 1 ["for", "keyFor"] ++
    named ["Symbol", "prototype"] 0 ["toString", "valueOf"]
  | "Error" =>
    named ["Error", "prototype"] 0 ["toString"]
  | "Number" =>
    named ["Number"] 1 ["isFinite", "isInteger", "isNaN", "isSafeInteger"] ++
    named ["Number"] 1 ["parseFloat"] ++
    named ["Number"] 2 ["parseInt"] ++
    named ["Number", "prototype"] 0 ["toLocaleString", "valueOf"] ++
    named ["Number", "prototype"] 1 ["toExponential", "toFixed", "toPrecision", "toString"]
  | "BigInt" =>
    named ["BigInt"] 2 ["asIntN", "asUintN"] ++
    named ["BigInt", "prototype"] 0 ["toLocaleString", "toString", "valueOf"]
  | "Math" =>
    named ["Math"] 0 ["random"] ++
    named ["Math"] 1 ["abs", "acos", "acosh", "asin"] ++
    named ["Math"] 1 ["asinh", "atan", "atanh", "cbrt"] ++
    named ["Math"] 1 ["ceil", "clz32", "cos", "cosh"] ++
    named ["Math"] 1 ["exp", "expm1", "floor", "fround"] ++
    named ["Math"] 1 ["f16round", "log", "log1p", "log10"] ++
    named ["Math"] 1 ["log2", "round", "sign", "sin"] ++
    named ["Math"] 1 ["sinh", "sqrt", "tan", "tanh"] ++
    named ["Math"] 1 ["trunc"] ++
    named ["Math"] 2 ["atan2", "hypot", "imul", "max"] ++
    named ["Math"] 2 ["min", "pow"]
  | "Date" =>
    named ["Date"] 0 ["now"] ++
    named ["Date"] 1 ["parse"] ++
    named ["Date"] 7 ["UTC"] ++
    named ["Date", "prototype"] 0 ["getDate", "getDay", "getFullYear", "getHours"] ++
    named ["Date", "prototype"] 0 ["getMilliseconds", "getMinutes", "getMonth", "getSeconds"] ++
    named ["Date", "prototype"] 0 ["getTime", "getTimezoneOffset", "getUTCDate", "getUTCDay"] ++
    named ["Date", "prototype"] 0 ["getUTCFullYear", "getUTCHours", "getUTCMilliseconds", "getUTCMinutes"] ++
    named ["Date", "prototype"] 0 ["getUTCMonth", "getUTCSeconds", "toDateString", "toISOString"] ++
    named ["Date", "prototype"] 0 ["toLocaleDateString", "toLocaleString", "toLocaleTimeString", "toString"] ++
    named ["Date", "prototype"] 0 ["toTimeString", "toUTCString", "valueOf"] ++
    named ["Date", "prototype"] 1 ["setDate", "setMilliseconds", "setTime", "setUTCDate"] ++
    named ["Date", "prototype"] 1 ["setUTCMilliseconds", "toJSON"] ++
    named ["Date", "prototype"] 2 ["setMonth", "setSeconds", "setUTCMonth", "setUTCSeconds"] ++
    named ["Date", "prototype"] 3 ["setFullYear", "setMinutes", "setUTCFullYear", "setUTCMinutes"] ++
    named ["Date", "prototype"] 4 ["setHours", "setUTCHours"]
  | "String" =>
    named ["String"] 1 ["fromCharCode", "fromCodePoint", "raw"] ++
    named ["String", "prototype"] 0 ["isWellFormed", "normalize", "toLocaleLowerCase", "toLocaleUpperCase"] ++
    named ["String", "prototype"] 0 ["toLowerCase", "toString", "toUpperCase", "toWellFormed"] ++
    named ["String", "prototype"] 0 ["trim", "trimEnd", "trimStart", "valueOf"] ++
    named ["String", "prototype"] 1 ["at", "charAt", "charCodeAt", "codePointAt"] ++
    named ["String", "prototype"] 1 ["concat", "endsWith", "includes", "indexOf"] ++
    named ["String", "prototype"] 1 ["lastIndexOf", "localeCompare", "match", "matchAll"] ++
    named ["String", "prototype"] 1 ["padEnd", "padStart", "repeat", "search"] ++
    named ["String", "prototype"] 1 ["startsWith"] ++
    named ["String", "prototype"] 2 ["replace", "replaceAll", "slice", "split"] ++
    named ["String", "prototype"] 2 ["substring"]
  | "RegExp" =>
    named ["RegExp"] 1 ["escape"] ++
    named ["RegExp", "prototype"] 0 ["toString"] ++
    named ["RegExp", "prototype"] 1 ["exec", "test"]
  | "Array" =>
    named ["Array"] 0 ["of"] ++
    named ["Array"] 1 ["from", "isArray"] ++
    named ["Array", "prototype"] 0 ["entries", "flat", "keys", "pop"] ++
    named ["Array", "prototype"] 0 ["reverse", "shift", "toLocaleString", "toReversed"] ++
    named ["Array", "prototype"] 0 ["toString", "values"] ++
    named ["Array", "prototype"] 1 ["at", "concat", "every", "fill"] ++
    named ["Array", "prototype"] 1 ["filter", "find", "findIndex", "findLast"] ++
    named ["Array", "prototype"] 1 ["findLastIndex", "flatMap", "forEach", "includes"] ++
    named ["Array", "prototype"] 1 ["indexOf", "join", "lastIndexOf", "map"] ++
    named ["Array", "prototype"] 1 ["push", "reduce", "reduceRight", "some"] ++
    named ["Array", "prototype"] 1 ["sort", "toSorted", "unshift"] ++
    named ["Array", "prototype"] 2 ["copyWithin", "slice", "splice", "toSpliced"] ++
    named ["Array", "prototype"] 2 ["with"]
  | "Map" =>
    named ["Map"] 2 ["groupBy"] ++
    named ["Map", "prototype"] 0 ["clear", "entries", "keys", "values"] ++
    named ["Map", "prototype"] 1 ["delete", "forEach", "get", "has"] ++
    named ["Map", "prototype"] 2 ["set"]
  | "Set" =>
    named ["Set", "prototype"] 0 ["clear", "entries", "values"] ++
    [⟨["Set", "prototype"], "keys", "values", 0⟩] ++
    named ["Set", "prototype"] 1 ["add", "delete", "difference", "forEach"] ++
    named ["Set", "prototype"] 1 ["has", "intersection", "isDisjointFrom", "isSubsetOf"] ++
    named ["Set", "prototype"] 1 ["isSupersetOf", "symmetricDifference", "union"]
  | "WeakMap" =>
    named ["WeakMap", "prototype"] 1 ["delete", "get", "has"] ++
    named ["WeakMap", "prototype"] 2 ["set"]
  | "WeakSet" =>
    named ["WeakSet", "prototype"] 1 ["add", "delete", "has"]
  | "ArrayBuffer" =>
    named ["ArrayBuffer"] 1 ["isView"] ++
    named ["ArrayBuffer", "prototype"] 0 ["transfer", "transferToFixedLength"] ++
    named ["ArrayBuffer", "prototype"] 1 ["resize"] ++
    named ["ArrayBuffer", "prototype"] 2 ["slice"]
  | "SharedArrayBuffer" =>
    named ["SharedArrayBuffer", "prototype"] 1 ["grow"] ++
    named ["SharedArrayBuffer", "prototype"] 2 ["slice"]
  | "DataView" =>
    named ["DataView", "prototype"] 1 ["getBigInt64", "getBigUint64", "getFloat16", "getFloat32"] ++
    named ["DataView", "prototype"] 1 ["getFloat64", "getInt8", "getInt16", "getInt32"] ++
    named ["DataView", "prototype"] 1 ["getUint8", "getUint16", "getUint32"] ++
    named ["DataView", "prototype"] 2 ["setBigInt64", "setBigUint64", "setFloat16", "setFloat32"] ++
    named ["DataView", "prototype"] 2 ["setFloat64", "setInt8", "setInt16", "setInt32"] ++
    named ["DataView", "prototype"] 2 ["setUint8", "setUint16", "setUint32"]
  | "Atomics" =>
    named ["Atomics"] 1 ["isLockFree"] ++
    named ["Atomics"] 2 ["load"] ++
    named ["Atomics"] 3 ["add", "and", "exchange", "or"] ++
    named ["Atomics"] 3 ["store", "sub", "notify", "xor"] ++
    named ["Atomics"] 4 ["compareExchange", "wait", "waitAsync"]
  | "JSON" =>
    named ["JSON"] 2 ["parse"] ++
    named ["JSON"] 3 ["stringify"]
  | "WeakRef" =>
    named ["WeakRef", "prototype"] 0 ["deref"]
  | "FinalizationRegistry" =>
    named ["FinalizationRegistry", "prototype"] 1 ["unregister"] ++
    named ["FinalizationRegistry", "prototype"] 2 ["register"]
  | "Iterator" =>
    named ["Iterator"] 1 ["from"] ++
    named ["Iterator", "prototype"] 0 ["toArray"] ++
    named ["Iterator", "prototype"] 1 ["drop", "every", "filter", "find"] ++
    named ["Iterator", "prototype"] 1 ["flatMap", "forEach", "map", "reduce"] ++
    named ["Iterator", "prototype"] 1 ["some", "take"]
  | "Promise" =>
    named ["Promise"] 0 ["withResolvers"] ++
    named ["Promise"] 1 ["all", "allSettled", "any", "race"] ++
    named ["Promise"] 1 ["reject", "resolve", "try"] ++
    named ["Promise", "prototype"] 1 ["catch", "finally"] ++
    named ["Promise", "prototype"] 2 ["then"]
  | "Reflect" => reflect
  | "Proxy" =>
    named ["Proxy"] 2 ["revocable"]
  | _ => []

-- Select by global name alone. Both an unknown family and an ambiguous
-- method lookup prevent a proof, regardless of the proposed descriptor.
def family : List Statement → Table
  | s :: _ => match s.target with
    | owner :: _ => standard owner
    | _ => []
  | _ => []

end JsProof.Test262.Properties
