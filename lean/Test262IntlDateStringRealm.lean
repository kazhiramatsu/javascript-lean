import Test262IntlDateStringRead
import Test262IntlDateKindConvert
import Test262IntlDateZonedDispatch

/-!
Projection of the four shared ordinary properties for Date and DateTimeFormat. The fresh Date and two thrown errors occupy different identities. Each conversion uses the heap left by the previous action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateString
open Values Objects


open IntlDateKind (dateProto created primitive numericGet)
open IntlBrand (plain function)
open Intl.DateString (text)
open Intl.Endpoints (Converted raise)
open Intl.DateClip (method)
open Dates (World Epoch)

abbrev Memory := Heap Nat

def initial (parts : Bool) : World Nat :=
  ⟨⟨(created parts).nodes ++ [plain,dateProto,function,function],0⟩,fun _ => none⟩
def world (parts : Bool) (n : Nat) :=
  Intl.DateString.fresh (initial parts) 13 (.finite n)

def proto := 12
def date := Objects.Value.object 16
def first (parts : Bool) (n : Nat) := (world parts n).heap
def second (parts : Bool) (n : Nat) := (raise proto (first parts n)).2

def getValue (w : World Nat) (h : Memory) (f self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome Nat Objects.Value) :=
  match f,args with
  | .object 15,[] =>
    (Dates.enter {w with heap:=h} self [] (fun _ e _ t => some (.normal e.value,t))).map
      (fun out => (out.1,out.2.heap))
  | _,_ => none

def isMethod (_ : Memory) : Objects.Value → Bool
  | .object 14 | .object 15 => true
  | _ => false

def ordinary (w : World Nat) : Conversion.Operations Nat :=
  ⟨numericGet,isMethod,getValue w⟩
def callback (w : World Nat) (h : Memory) (f self : Objects.Value) (args : List Objects.Value) :=
  match f,args with
  | .object 14,[hint] => Dates.ToPrimitive.run (ordinary w) h self hint
  | _,_ => getValue w h f self args

def ops (parts : Bool) (n : Nat) : Strings.Ops Nat :=
  ⟨⟨fun _ => none,fun _ => none,NumericText.toNumber⟩,⟨numericGet,isMethod,callback (world parts n)⟩,
    primitive,fun _ _ => none⟩

def num (n : Nat) := Number.ofInt (Int.ofNat n)
structure Read (parts : Bool) (n : Nat) (h : Memory) : Prop where
  dateSlot : (world parts n).internal 16 = some (.finite n)
  symbol : ∀ call, Get call h 16 (.symbol primitive) date 3 (.normal (.object 14),h)
  call : Dates.ToPrimitive.Steps (ordinary (world parts n)) h (Conversion.Exotic.argument (some .number))
    date (.normal (Intl.DateKind.box (num n)),h)
  valueOf : ∀ call, Get call h 16 Conversion.valueOfKey date 3 (.normal (.object 15),h)
  value : Conversion.Ordinary (ordinary (world parts n)) h 16 .number
    (.normal (Intl.DateKind.box (num n)),h)
  measured : Converted (method parts) (ops parts n) h date (.normal (.instant (num n)),h)

theorem reads (parts : Bool) (n : Nat) :
    Read parts n (first parts n) ∧ Read parts n (second parts n) := by
  constructor <;> refine ⟨rfl,fun _ => get_iff.mpr rfl,Dates.ToPrimitive.run_iff.mp rfl,
    fun _ => get_iff.mpr rfl,Conversion.ordinary_iff.mp rfl,?_⟩
  all_goals cases parts <;> exact Strings.coerce_iff.mp rfl

end JsProof.Test262.IntlDateString
