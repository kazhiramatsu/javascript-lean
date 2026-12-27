import Test262IntrinsicOwnSyntax

/-!
Read the intrinsic inventory, never the assertions, to obtain the initial shape.
Use the existing method and constant tables first. Explicit exceptions cover
read-only Number data, ordinary prototype constructors, and RegExp accessors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Address.statement (a : Address) : Properties.Statement :=
  ⟨a.owner,a.property,none,false,false,false⟩

def Address.table (a : Address) := Properties.familyAt a.owner a.property

def methodAt (a : Address) := Properties.lookup a.table a.statement

theorem method_registered {a : Address} {p : Properties.Site} (h : methodAt a = some p) :
    p.entry ∈ a.table ∧ p.entry.locate a.statement = some p.field :=
  Properties.lookup_site h

inductive Supplement where
  | number | constructor | regexpGetter

inductive Origin where
  | constant (p : Constants.Site)
  | method (p : Properties.Site)
  | extra (kind : Supplement)

def Origin.shape : Origin → Shape
  | .constant p => .data p.mutable false p.mutable
  | .method p => .data p.writable false true
  | .extra .number => .data false false false
  | .extra .constructor => .data true false true
  | .extra .regexpGetter => .getter false true

theorem method_shape (p : Properties.Site) (fn : ObjectId) :
    (Origin.method p).shape.Matches (p.descriptor fn) := ⟨_,rfl⟩

theorem constant_shape (p : Constants.Site) (ids : Constants.Addresses) :
    (Origin.constant p).shape.Matches (p.descriptor ids) := ⟨_,rfl⟩

def ordinaryConstructor (root : String) : Bool :=
  ["Object","Function","Boolean","Error","EvalError","RangeError","ReferenceError",
   "SyntaxError","TypeError","URIError","Number","Date","String","RegExp","Array"].contains root

def supplement : List String → String → Option Supplement
  | ["Number"],k =>
    if ["MAX_VALUE","MIN_VALUE","NaN","NEGATIVE_INFINITY","POSITIVE_INFINITY"].contains k
    then some .number else none
  | [owner,"prototype"],"constructor" =>
    if ordinaryConstructor owner then some .constructor else none
  | ["RegExp","prototype"],k =>
    if ["dotAll","flags","global","hasIndices","ignoreCase","multiline","source",
        "sticky","unicode","unicodeSets"].contains k then some .regexpGetter else none
  | _,_ => none

def lookup (a : Address) : Option Origin :=
  match Constants.siteAt a.owner a.property with
  | some p => some (.constant p)
  | none =>
    match supplement a.owner a.property with
    | some p => some (.extra p)
    | none => (methodAt a).map .method

theorem by_method {a : Address} {p : Properties.Site} (found : lookup a = some (.method p)) :
    p.entry ∈ a.table ∧ p.entry.locate a.statement = some p.field := by
  apply method_registered
  rw [lookup] at found
  split at found
  · cases found
  split at found
  · cases found
  next =>
    cases h : methodAt a with
    | none => rw [h] at found; cases found
    | some m => rw [h] at found; cases found; rfl

def Program.origin (p : Program) := lookup p.site

theorem same_site {p q : Program} (same : p.site = q.site) : p.origin = q.origin :=
  congrArg lookup same
end JsProof.Test262.IntrinsicOwn
