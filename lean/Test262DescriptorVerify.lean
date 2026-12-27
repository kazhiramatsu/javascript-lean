import Test262DescriptorProbe

/-! A fresh expectation object may contain any subset of descriptor
fields. For this pinned version of verifyProperty, get and set are legal
field names but the helper makes no identity comparison on them. Tests
that compare accessor identities must execute separate assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

open Objects.Properties

def expectation : Expr → Bool
  | .literal | .scalar (.constant .undef) => true
  | .field prior _ _ => expectation prior
  | _ => false

def supportedField (prop : Key × Descriptor) : Bool :=
  match prop with
  | (.string s,.data ..) => order.any (fun field => s == Assignments.ascii field.spelling)
  | _ => false

def requested (desc : Object) (f : Field) : Option V :=
  match desc.own f.key with
  | some (.data v ..) => some v
  | _ => none

def flagAt (desc : Object) (f : Field) : Option (Option Bool) :=
  match requested desc f with
  | none | some (.primitive .undef) => some none
  | some (.primitive (.flag b)) => some (some b)
  | _ => none

def valueAt (h : Store) (i : ObjectId) (k : Key) (original : Descriptor)
    (desc : Object) : Option Store := do
  let some expected := requested desc .value | return h
  let value := match original with
    | .data v .. => v
    | .accessor .. => Objects.Value.undef
  guard (Test262.Properties.same expected value)
  let (.normal x,t) ← get invoke h i k (.object i) h.nodes.length | none
  guard (Test262.Properties.same expected x)
  return t

def checkEnumerable (h : Store) (i : ObjectId) (k : Key) (original : Descriptor)
    (desc : Object) : Option Store := do
  let some flag ← flagAt desc .enumerable | return h
  guard (flag == original.enumerable)
  guard (flag == (← enumerable h i k))
  return h

def checkWritable (h : Store) (i : ObjectId) (k : Key) (original : Descriptor)
    (desc : Object) : Option Store := do
  let some flag ← flagAt desc .writable | return h
  let .data _ w .. := original | none
  guard (flag == w)
  let (changed,t) ← writable h i k
  guard (flag == changed)
  return t

def checkConfigurable (h : Store) (i : ObjectId) (k : Key) (original : Descriptor)
    (desc : Object) : Option Store := do
  let some flag ← flagAt desc .configurable | return h
  guard (flag == original.configurable)
  let (deleted,t) ← configurable h i k
  guard (flag == deleted)
  return t

def verifyPresent (h : Store) (i : ObjectId) (k : Key) (original : Descriptor)
    (desc : Object) (undo : Bool) : Option Store := do
  guard (desc.properties.all supportedField)
  let a ← valueAt h i k original desc
  let b ← checkEnumerable a i k original desc
  let c ← checkWritable b i k original desc
  let d ← checkConfigurable c i k original desc
  if undo then restore d i k original else return d

def verify (h : Store) (obj key expected : V) (undo : Bool) : Option Store := do
  let i ← receiver h obj
  let o ← h.node i
  let k ← asKey key
  guard (accessible h i k)
  match o.own k,expected with
  | none,.primitive .undef => return h
  | some original,.object j =>
    let desc ← h.node j
    verifyPresent h i k original desc undo
  | _,_ => none

end JsProof.Test262.DescriptorScripts
