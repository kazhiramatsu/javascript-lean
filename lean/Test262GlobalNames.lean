import Test262RealmNames

/-! The descriptor profile permits local constructors with capitalized
names. Check the wider set against the full global property list for
all enabled harness combinations, including inherited properties. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Realm

def scriptNames : List String := names ++
  [ "Array", "ArrayBuffer", "AsyncDisposableStack", "Atomics", "BigInt", "BigInt64Array",
    "BigUint64Array", "Boolean", "DataView", "Date", "DisposableStack",
    "FinalizationRegistry", "Float16Array", "Float32Array", "Float64Array", "Function",
    "INFINITY", "Infinity", "Int16Array", "Int32Array", "Int8Array", "Intl", "Iterator",
    "JSON", "Map", "Math", "NaN", "Number", "Object", "Promise", "Proxy", "Reflect",
    "RegExp", "Set", "SharedArrayBuffer", "String", "Symbol", "Uint16Array", "Uint32Array",
    "Uint8Array", "Uint8ClampedArray", "WeakMap", "WeakRef", "WeakSet", "WebAssembly",
    "asyncTest" ]

def scriptIdentifier (s : String) : Bool :=
  identifier s && (bytes s).head?.any
    (fun c => 'a' ≤ c && c ≤ 'z' || 'A' ≤ c && c ≤ 'Z' || c == '_') &&
    !scriptNames.contains s

theorem script_excluded {x : String} (global : scriptNames.contains x = true) :
    scriptIdentifier x = false := by
  rw [scriptIdentifier,global]
  exact Bool.and_false _

theorem not_global {x : String} (localName : scriptIdentifier x = true) :
    scriptNames.contains x = false := by
  cases known : scriptNames.contains x with
  | false => rfl
  | true => rw [script_excluded known] at localName; cases localName

end JsProof.Test262.Realm
