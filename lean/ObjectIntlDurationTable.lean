import ObjectIntlDurationEvents
import ObjectIntlResultEntries
import ObjectIntlResultField

/-!
ECMA-402 (2026) §13.3.2, Table 21. Build an ordinary result with
style/display pairs in order, spelling internal fractional styles as
"numeric" and skipping an undefined fractionalDigits slot. Arbitrary
resolved locale and numbering-system text stays separate from reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Styles
open Values (Text)
open Options (ascii field)
open ResultTable (Good result write own)
open Enumerate (spelling)

def header := ["locale","numberingSystem","style"]

def labels (ks : List Axis) (includeDigits : Bool) : List Text :=
  (header ++ ks.flatMap (fun k => [k.name,displayName k]) ++
    (if includeDigits then ["fractionalDigits"] else [])).map ascii

def Slots.names (s : Slots) : List Text :=
  labels (s.pairs.map Prod.fst) s.fraction.isSome

def text (v : String) : Value := spelling (ascii v)

def lookup (k : Text) : List (Axis × Setting) → Value
  | [] => .undef
  | (a,r)::rs =>
    if k = ascii a.name then text r.style.publicName
    else if k = ascii (displayName a) then text r.display.name
    else lookup k rs

def Slots.slot (s : Slots) (k : Text) : Value :=
  if k = ascii "style" then text s.base.name
  else if k = ascii "fractionalDigits" then
    match s.fraction with
    | some n => .primitive (.number (.ofNat n))
    | none => .undef
  else lookup k s.pairs

def Slots.payload (s : Slots) (locale numbers k : Text) : Value :=
  if k = ascii "locale" then spelling locale
  else if k = ascii "numberingSystem" then spelling numbers
  else s.slot k

def Slots.object (s : Slots) (locale numbers : Text) :=
  result (s.payload locale numbers) s.names

def has (k : Text) (ks : List Text) := ks.any (fun x => decide (k = x))

theorem has_iff {k ks} : has k ks = true ↔ k ∈ ks := by
  induction ks with
  | nil => exact ⟨fun e => Bool.noConfusion e,fun m => by cases m⟩
  | cons a ks ih =>
    rw [has,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.mem_cons]
    exact or_congr Iff.rfl ih

def Slots.project (s : Slots) (key : String) :=
  if has (ascii key) s.names then some (s.slot (ascii key)) else none

private theorem missing {k : Text} {ks : List Text} {o : Object} (no : k ∉ ks)
    (absent : o.own (.string k) = none) (fill : ResultTable.Payload) :
    (write fill o ks).own (.string k) = none := by
  induction ks generalizing o with
  | nil => exact absent
  | cons a ks ih =>
    rw [write]
    apply ih (fun m => no (.tail _ m))
    have ne : Key.string k ≠ .string a := fun eq => no ((Key.string.inj eq).symm ▸ List.Mem.head _)
    rw [Object.own_put_other _ ne]
    exact absent

def unbound (k : String) := decide (ascii k ≠ ascii "locale" ∧ ascii k ≠ ascii "numberingSystem")

theorem descriptor (s : Slots) (locale numbers : Text) {k : String} (ok : unbound k = true) :
    (s.object locale numbers).own (field k) = (s.project k).map Descriptor.fresh := by
  rw [unbound,decide_eq_true_eq] at ok
  rw [Slots.object,Slots.project]
  by_cases mem : has (ascii k) s.names = true
  · rw [ite_eq_left mem,field,own (has_iff.mp mem),Slots.payload,ite_eq_right ok.1,ite_eq_right ok.2]
    rfl
  · rw [ite_eq_right mem]
    exact missing (fun m => mem (has_iff.mpr m)) rfl _

theorem prototype (fill : ResultTable.Payload) (ks : List Text) :
    (result fill ks).prototype = some 0 := by
  have keep (o : Object) : (write fill o ks).prototype = o.prototype := by
    induction ks generalizing o with
    | nil => rfl
    | cons a ks ih => rw [write,ih];rfl
  exact keep _

theorem observation {s : Slots} {locale numbers : Text} {k : String} (ok : unbound k = true)
    {h : Store} {i} (base : h.node 0 = some {}) (node : h.node i = some (s.object locale numbers)) :
    ResultField.Visible h i k (s.project k) :=
  ResultField.visible node (prototype _ _) (descriptor _ _ _ ok) base rfl rfl

end JsProof.Objects.Intl.Duration.Styles
