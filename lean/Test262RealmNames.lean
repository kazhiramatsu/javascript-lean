import Syntax

/-!
The Script fragments run in a fresh realm with the pinned harness.
A free reference cannot stand for an absent binding if a global property,
an inherited property, a Test262 helper or a monitoring callback supplies it.
The observer checks these names against the pinned realm at replay time.
-/
namespace JsProof.Test262.Realm

def names : List String :=
  [ "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__", "__proto__",
    "console", "constructor", "decodeURI", "decodeURIComponent", "encodeURI", "encodeURIComponent",
    "escape", "eval", "globalThis", "hasOwnProperty", "isFinite", "isNaN", "isPrototypeOf",
    "parseFloat", "parseInt", "propertyIsEnumerable", "toLocaleString", "toString", "undefined",
    "unescape", "valueOf", "assert", "compareArray", "formatIdentityFreeValue", "formatSimpleValue",
    "isNegativeZero", "isPrimitive", "__String", "__defineProperty", "__getOwnPropertyDescriptor",
    "__getOwnPropertyNames", "__getTypedArrayByteLength", "__hasOwnProperty", "__isArray", "__join",
    "__max", "__propertyIsEnumerable", "__push", "_isCanonicalNumericIndexString", "_isTypedArray",
    "_toNumber", "isConfigurable", "isEnumerable", "isSameValue", "isWritable", "verifyAccessorProperty",
    "verifyCallableProperty", "verifyConfigurable", "verifyEnumerable", "verifyEqualTo",
    "verifyNotConfigurable", "verifyNotEnumerable", "verifyNotWritable", "verifyPrimordialAccessorProperty",
    "verifyPrimordialCallableProperty", "verifyPrimordialProperty", "verifyProperty", "verifyWritable",
    "checkSequence", "checkSettledPromises", "__consolePrintHandle__", "report", "assertionFailure", "print",
    "Error", "AggregateError", "EvalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError",
    "URIError", "SuppressedError", "Test262Error" ]

-- A zero-argument error constructor occupies its own checked name. This
-- subset admits no operations on prototypes or aliases of the constructor.
def freshError (x : String) : Bool :=
  identifier x && (bytes x).head?.any (fun c => 'A' ≤ c && c ≤ 'Z') &&
    decide ((bytes x).reverse.take 5 = ['r','o','r','r','E']) && !names.contains x

def available (x : String) : Bool :=
  identifier x && (bytes x).head?.any (fun c => 'a' ≤ c && c ≤ 'z' || c == '_') &&
    !names.contains x

theorem excluded {x} (h : names.contains x = true) : available x = false := by
  rw [available,h]
  exact Bool.and_false _

theorem unreserved {x} (h : available x = true) : names.contains x = false := by
  cases known : names.contains x with
  | false => rfl
  | true => rw [excluded known] at h; cases h

end JsProof.Test262.Realm
