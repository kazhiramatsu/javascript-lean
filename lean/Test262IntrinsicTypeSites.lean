import Test262IntrinsicTypeSyntax

/-!
Intrinsic lookup is independent of every observed value and message.
A method slot and the metadata of a method are different sites. Only
the former yields a callable reference. Well-known symbols are the
thirteen string-named entries in ECMA-262 (2025) §6.1.5.1.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def wellKnown (k : String) : Bool :=
  ["asyncIterator","hasInstance","isConcatSpreadable","iterator","match","matchAll",
   "replace","search","species","split","toPrimitive","toStringTag","unscopables"].contains k

def globalShape (name : String) : Option Shape :=
  if ["JSON","Math","Reflect","Atomics"].contains name then some .object
  else (Properties.intrinsicArity name).map .function

def methodShape (a : IntrinsicOwn.Address) : Option Shape :=
  match IntrinsicOwn.methodAt a with
  | some ⟨entry,.method⟩ => some (.function entry.length)
  | _ => none

theorem method_known {a : IntrinsicOwn.Address} {s : Shape}
    (found : methodShape a = some s) :
    ∃ m ∈ a.table, m.locate a.statement = some .method ∧ s = .function m.length := by
  rw [methodShape] at found
  cases h : IntrinsicOwn.methodAt a with
  | none => rw [h] at found; cases found
  | some site =>
    rw [h] at found
    obtain ⟨m,k⟩ := site
    cases k with
    | method =>
      have member := IntrinsicOwn.method_registered h
      cases found
      exact ⟨m,member.1,member.2,rfl⟩
    | _ => cases found

def lookup : Path → Option Shape
  | .global name => globalShape name
  | .member name k => methodShape ⟨[name,"prototype"],k⟩
  | .field name k =>
    if (globalShape name).isNone then none
    else if k == "prototype" && Constants.hasPrototype name then
      some (if name == "Function" then .function 0 else .object)
    else if name == "Symbol" && wellKnown k then some .symbol
    else match (if name == "Math" then Constants.math k else none) with
      | some p => some (.numeric p)
      | none => methodShape ⟨[name],k⟩

def Program.site (p : Program) : Option Shape := lookup p.claim.source

theorem same_site {p q : Program} (h : p.claim.source = q.claim.source) :
    p.site = q.site := congrArg lookup h

def Program.check (p : Program) : Bool :=
  match p.site with
  | none => false
  | some s => p.claim.agrees s && (!p.notNaN || s.constant)
end JsProof.Test262.IntrinsicType
