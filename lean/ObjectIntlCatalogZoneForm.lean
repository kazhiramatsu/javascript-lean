import ObjectIntlCatalogProbe

/-!
Enough of the testIntl.js time-zone helper for ordinary IANA
components and fixed GMT offsets. The admitted domain excludes names
whose components begin with a dot, digits outside the offset, and
SystemV or bare POSIX numeric forms. No generic RegExp claim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Options (ascii)

def slash : Text → Text × List Text
  | [] => ([],[])
  | c::cs =>
    let (x,xs) := slash cs
    if c = 47 then ([],x::xs) else (c::x,xs)

def head (c : Nat) := upper c || Language.letter c || c == 95

def component : Text → Bool
  | [] => false
  | c::cs => head c && decide (cs.length ≤ 13) &&
    cs.all (fun n => head n || n == 46 || n == 45)

def regular (x : Text) :=
  let (first,rest) := slash x
  component first && rest.all component

def offsetDigits : Text → Bool
  | [n] => Language.digit n
  | [m,n] => Language.digit m && Language.digit n
  | _ => false

def offset : Text → Bool
  | 69::116::99::47::71::77::84::s::ns => (s == 43 || s == 45) && offsetDigits ns
  | _ => false

def utcLink (x : Text) := decide (x = ascii "Etc/UTC" ∨ x = ascii "Etc/GMT")

def zoneTest (x : Text) :=
  if x = ascii "UTC" then true
  else if utcLink x then false
  else regular x || offset x

def Portable (x : Text) := utcLink x = false ∧ (regular x = true ∨ offset x = true)

theorem portable {x} (p : Portable x) : zoneTest x = true := by
  rw [zoneTest]
  split
  · rfl
  · rw [p.1]
    exact (Bool.or_eq_true ..).mpr p.2

end JsProof.Objects.Intl.Catalogue
