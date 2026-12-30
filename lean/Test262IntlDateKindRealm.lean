import Test262Reflexivity
import Test262IntlDateKindSyntax
import Test262IntlUnboundMethodsExtract
import ObjectIntlCanonicalList
import ObjectIntlDateKindSlots
import ObjectDateHint
import ObjectDateNumber

/-!
Fresh branded formatter, ordinary Date with its inherited @@toPrimitive and valueOf, an independent user valueOf and seven separate Temporal receivers. The extra state counts user effects. Numbered identities only describe the live projection of this closed realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


open Intl.Options (field ascii)
open IntlBrand (r initial plain function)
open IntlUnboundMethods (ops tagged)
open Intl.DateKind (marks receiver index)
open Temporal (Family)
abbrev Memory := Heap Nat

def site (parts : Bool) : IntlBrand.Site :=
  ⟨Intl.Service.dateTime.name,method parts,false,false⟩
def created (parts : Bool) := ((initial (site parts)).allocate tagged).2
def brand := Intl.register IntlBrand.empty 11 .dateTime
def primitive := Symbols.Constant.toPrimitive.id
def dateProto := (plain.put (.symbol primitive) (.data (.object 14) false false true)).put
  Conversion.valueOfKey (IntlBrand.method 15)
def counter := plain.put Conversion.valueOfKey (.fresh (.object 17))

def heap (parts : Bool) (count : Nat) : Memory :=
  ⟨(created parts).nodes ++ [{prototype:=some 13},dateProto,function,function,counter,function,
    plain,plain,plain,plain,plain,plain,plain],count⟩

def requested : Scenario → List Text
  | .grid _ => [ascii "en-US"]
  | .count => []

structure Constructed (parts : Bool) (c : Scenario) : Prop where
  selected : Intl.Canonical.Selected [] (requested c) (requested c)
  origin : Intl.instanceAt ops (fun _ => r.holder) r.ctor (initial (site parts)) =
    some (.normal 11,created parts)
  slot : brand 11 Intl.Service.dateTime.name = true
  dispatch : ∀ count call, Get call (heap parts count) 11 (field (method parts)) (.object 11) 2
    (.normal (.object r.function),heap parts count)
  temporal : ∀ count f, f ≠ Family.duration → (heap parts count).node (index f) = some plain

theorem constructed (parts c) : Constructed parts c := by
  refine ⟨Intl.Canonical.selected ?_,?_,rfl,?_,?_⟩
  · cases c <;> rfl
  · cases parts <;> rfl
  · intro count call
    refine ⟨_,.parent (o:=tagged) rfl rfl rfl
      (.own (o:=plain.put (field (method parts)) (IntlBrand.method r.function)) ?_
        (Object.own_put ..)),.data⟩
    cases parts <;> rfl
  · intro count f keep
    cases f <;> first | rfl | exact False.elim (keep rfl)

def now (n : Nat) (h : Memory) : Dates.World Nat :=
  ⟨h,fun i => if i = 12 then some (.finite n) else none⟩

def noGetters : Calls Nat := fun _ _ _ h => (.typeError,h)
def numericGet (h : Memory) (i : Nat) (k : Key) := get noGetters h i k (.object i) 3
def isMethod (_ : Memory) : Objects.Value → Bool
  | .object 14 | .object 15 | .object 17 => true
  | _ => false

def ordinaryCall (n : Nat) (h : Memory) : Objects.Value → Objects.Value →
    List Objects.Value → Option (Outcome Nat Objects.Value)
  | .object 15,self,[] =>
    (Dates.enter (now n h) self [] (fun _ e _ w => some (.normal e.value,w))).map
      (fun out => (out.1,out.2.heap))
  | .object 17,.object 16,[] => some (.normal (.primitive (.number .nan)),{h with extra:=h.extra+1})
  | _,_,_ => none

def ordinaryOps (n : Nat) : Conversion.Operations Nat :=
  ⟨numericGet,isMethod,ordinaryCall n⟩

def callback (n : Nat) (h : Memory) (f self : Objects.Value) (args : List Objects.Value) :=
  match f,args with
  | .object 14,[hint] => Dates.ToPrimitive.run (ordinaryOps n) h self hint
  | _,_ => ordinaryCall n h f self args

def hooks (n : Nat) : Strings.Ops Nat :=
  ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,⟨numericGet,isMethod,callback n⟩,
    primitive,fun _ _ => none⟩

end JsProof.Test262.IntlDateKind
