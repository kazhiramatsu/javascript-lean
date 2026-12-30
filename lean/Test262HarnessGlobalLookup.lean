import Test262HarnessSelfAtom
import ObjectCallbackFrames
import ObjectIdentityCompare

/-!
Global object binding and the two different failure paths of wellKnownIntrinsicObjects.js. Unqueried initializer outcomes can be chosen arbitrarily without changing any of the three answers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessGlobal
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

inductive Helper where
  | thisObject | intrinsic
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Query where
  | array | hidden | absent
  deriving Repr, DecidableEq, Lean.ToExpr

def Query.name : Query → String
  | .array => "%Array%"
  | .hidden => "%AsyncFromSyncIteratorPrototype%"
  | .absent => "%NotSoWellKnownIntrinsicObject%"

inductive Program where
  | thisObject (expectedType : Text)
  | intrinsic (first second third : Query)
  deriving Repr, Lean.ToExpr

def root : V := .object 1

def ctor : V := .object HarnessSelf.initial.nodes.length

def base : World :=
  let h := (HarnessSelf.initial.allocate {prototype := some 27}).2
  let globals := (h.node 1).getD {}
  h.setNode 1 {globals with properties :=
    (key "Array",.data ctor true false true)::globals.properties}

def noBox : Assign.Boxing TryCatch.State := fun _ _ => none

theorem dynamic_call (h : World) :
    ArrayCallback.BindsThis noBox 1 h false .undef root h ∧
    ArrayCallback.bindThis noBox 1 false h .undef = some (root,h) ∧
    ArrayCallback.bindThis noBox 1 true h .undef = some (.undef,h) :=
  ⟨.undef,rfl,rfl⟩

def helperState := (HarnessSelf.declare false "__globalObject" root base).getD base

def after (name : String) (value : V) (h : World) :=
  (HarnessSelf.declare false name value h).getD h

def GlobalRun (strict : Bool) (expected : Text) :=
  ∃ h t g,
    ArrayCallback.BindsThis noBox 1 base false .undef g base ∧
    HarnessSelf.declare false "__globalObject" g base = some h ∧
    fetch false "__globalObject" h = some g ∧
    HarnessSelf.declare strict "gO" g h = some t ∧
    fetch strict "gO" t = some g ∧
    (∃ i, g = .object i ∧ HarnessSelf.callable g = false) ∧
    Identity.same g root = true ∧ expected = ascii "object"

theorem global_iff (strict : Bool) : GlobalRun strict expected ↔ expected = ascii "object" := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,same⟩; exact same
  · intro same
    refine ⟨helperState,after "gO" root helperState,root,(dynamic_call _).1,rfl,rfl,?_,?_,
      ⟨1,rfl,rfl⟩,rfl,same⟩ <;> cases strict <;> rfl

/-- Names in the authenticated table, in declaration order. Inaccessible entries stay in the list. -/
def names : List String :=
  ["%AggregateError%","%Array%","%ArrayBuffer%","%ArrayIteratorPrototype%",
   "%AsyncFromSyncIteratorPrototype%","%AsyncFunction%","%AsyncGeneratorFunction%","%AsyncGeneratorPrototype%",
   "%AsyncIteratorPrototype%","%Atomics%","%BigInt%","%BigInt64Array%",
   "%BigUint64Array%","%Boolean%","%DataView%","%Date%",
   "%decodeURI%","%decodeURIComponent%","%encodeURI%","%encodeURIComponent%",
   "%Error%","%eval%","%EvalError%","%FinalizationRegistry%",
   "%Float32Array%","%Float64Array%","%ForInIteratorPrototype%","%Function%",
   "%GeneratorFunction%","%GeneratorPrototype%","%Int8Array%","%Int16Array%",
   "%Int32Array%","%isFinite%","%isNaN%","%Iterator%",
   "%IteratorHelperPrototype%","%JSON%","%Map%","%MapIteratorPrototype%",
   "%Math%","%Number%","%Object%","%parseFloat%",
   "%parseInt%","%Promise%","%Proxy%","%RangeError%",
   "%ReferenceError%","%Reflect%","%RegExp%","%RegExpStringIteratorPrototype%",
   "%Set%","%SetIteratorPrototype%","%SharedArrayBuffer%","%String%",
   "%StringIteratorPrototype%","%Symbol%","%SyntaxError%","%ThrowTypeError%",
   "%TypedArray%","%TypeError%","%Uint8Array%","%Uint8ClampedArray%",
   "%Uint16Array%","%Uint32Array%","%URIError%","%WeakMap%",
   "%WeakRef%","%WeakSet%","%WrapForValidIteratorPrototype%","%escape%",
   "%unescape%","%Intl%","%Intl.Collator%","%Intl.DateTimeFormat%",
   "%Intl.DisplayNames%","%Intl.DurationFormat%","%Intl.ListFormat%","%Intl.Locale%",
   "%Intl.NumberFormat%","%Intl.PluralRules%","%Intl.RelativeTimeFormat%","%Intl.Segmenter%",
   "%IntlSegmentIteratorPrototype%","%IntlSegmentsPrototype%","%Temporal%"]

def generated (other : String → V) (k : String) : V :=
  if k = Query.array.name then ctor else
  if k = Query.hidden.name then .undef else other k

inductive Answer where
  | found (value : V) | inaccessible | unknown
  deriving DecidableEq

def lookup (read : String → V) (k : String) : List String → Answer
  | [] => .unknown
  | x::xs => if x = k then
      let v := read x
      if v = .undef then .inaccessible else .found v
    else lookup read k xs

def answer : Query → Answer
  | .array => .found ctor
  | .hidden => .inaccessible
  | .absent => .unknown

theorem first_hit (read : String → V) (tail : List String) (k : String) :
    lookup read k (k::tail) =
      if read k = .undef then .inaccessible else .found (read k) := by
  rw [lookup,ite_eq_left rfl]

theorem projected (other : String → V) (q : Query) :
    lookup (generated other) q.name names = answer q := by
  cases q <;> rfl

theorem helper_inputs :
    names.length = 87 ∧ fetch false "Array" base = some ctor ∧
    answer .hidden ≠ answer .absent := by
  exact ⟨rfl,rfl,fun no => by cases no⟩

end JsProof.Test262.HarnessGlobal
