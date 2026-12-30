import Test262IntlDateKindCreate

/-!
Resolve the actual ordinary properties before dispatching either callback. The inherited Date exotic method is called with hint number and performs its own OrdinaryToPrimitive. Only the user callback mutates the counter. The two range arguments share the resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


open Intl.DateKind (receiver marks ready box Converted Rejects conflict)
open Temporal (Family)
open Conversion (Ordinary valueOfKey)

abbrev user := Objects.Value.object 16
abbrev date := Objects.Value.object 12
abbrev self := Objects.Value.object 11
def millis (n : Nat) := Number.ofInt (Int.ofNat n)

structure ReadsDate (parts : Bool) (n c : Nat) : Prop where
  slot : (now n (heap parts c)).internal 12 = some (.finite n)
  symbol : ∀ call, Get call (heap parts c) 12 (.symbol primitive) date 3
    (.normal (.object 14),heap parts c)
  method : ∀ call, Get call (heap parts c) 12 valueOfKey date 3 (.normal (.object 15),heap parts c)
  hint : Dates.ToPrimitive.Steps (ordinaryOps n) (heap parts c) (Conversion.Exotic.argument (some .number))
    date (.normal (box (millis n)),heap parts c)
  internal : Ordinary (ordinaryOps n) (heap parts c) 12 .number
    (.normal (box (millis n)),heap parts c)
  formattable : Converted marks (hooks n) (heap parts c) date (box (millis n)) (heap parts c)

theorem readsDate (parts n c) : ReadsDate parts n c := by
  refine ⟨rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    Dates.ToPrimitive.run_iff.mp rfl,Conversion.ordinary_iff.mp rfl,?_⟩
  exact Intl.DateKind.convert_iff.mp rfl

structure Counts (parts : Bool) (c : Nat) : Prop where
  symbol : ∀ call, Get call (heap parts c) 16 (.symbol primitive) user 3
    (.normal .undef,heap parts c)
  method : ∀ call, Get call (heap parts c) 16 valueOfKey user 3 (.normal (.object 17),heap parts c)
  invokes : Ordinary (hooks 0).conversion (heap parts c) 16 .number
    (.normal (box .nan),heap parts (c+1))
  formattable : Converted marks (hooks 0) (heap parts c) user (box .nan) (heap parts (c+1))

theorem counts (parts c) : Counts parts c :=
  ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,Conversion.ordinary_iff.mp rfl,
    Intl.DateKind.convert_iff.mp rfl⟩

variable {f : Family} {parts : Bool} {n : Nat}

def Rejected (parts : Bool) (n c : Nat) (x y : Objects.Value) (count : Nat) :=
  Rejects brand marks (hooks n) (heap parts c) self x y (heap parts count)

theorem beforeDate (ok : f ≠ .duration) :
    Rejected parts n 0 (receiver f) date 0 :=
  (Intl.DateKind.rejects_iff (i:=11) rfl rfl (.slot (ready ok))
    (readsDate parts n 0).formattable).mpr (Intl.DateKind.numberRight (ready ok) _)

theorem afterDate (ok : f ≠ .duration) :
    Rejected parts n 0 date (receiver f) 0 :=
  (Intl.DateKind.rejects_iff (i:=11) rfl rfl (readsDate parts n 0).formattable
    (.slot (ready ok))).mpr (Intl.DateKind.numberLeft (ready ok) _)

theorem beforeUser (ok : f ≠ .duration) (c : Nat) :
    Rejected parts 0 c (receiver f) user (c+1) :=
  (Intl.DateKind.rejects_iff (i:=11) rfl rfl (.slot (ready ok))
    (counts parts c).formattable).mpr (Intl.DateKind.numberRight (ready ok) _)

theorem afterUser (ok : f ≠ .duration) (c : Nat) :
    Rejected parts 0 c user (receiver f) (c+1) :=
  (Intl.DateKind.rejects_iff (i:=11) rfl rfl (counts parts c).formattable
    (.slot (ready ok))).mpr (Intl.DateKind.numberLeft (ready ok) _)

theorem different {g : Family} (a : f ≠ .duration) (b : g ≠ .duration) (ne : f ≠ g) :
    Rejected parts n 0 (receiver f) (receiver g) 0 :=
  (Intl.DateKind.rejects_iff (i:=11) rfl rfl (.slot (ready a)) (.slot (ready b))).mpr
    (Intl.DateKind.mismatch a b ne)

end JsProof.Test262.IntlDateKind
