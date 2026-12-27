import Test262StringFlagsLiteral

/-! A literal and a RegExp constructor with a primitive pattern and
flags both reach RegExpInitialize. This fragment admits single ASCII
letters, digits and the wildcard. Syntax failure at run time is
available only for constructors. A literal with illegal flags never
passes the Script reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11500

namespace JsProof.Test262.RegexpFlagAccess
open Objects
open RegExpFlags (Flag)
open StringFlags (prototype reading origin literal initial create)
open Values (Text)

def Admissible (fs : Text) : Prop :=
  StringFlags.Parser.Unique fs ∧ (fs.contains 117 && fs.contains 118) = false

theorem allowed (f : Flag) :
    RegExpFlags.order.any (fun g => g.unit == f.unit) = true := by cases f <;> rfl

theorem unique_iff :
    StringFlags.legal fs = true ↔ StringFlags.Parser.Unique fs := by
  refine ⟨StringFlags.Parser.unique,?_⟩
  intro h
  induction h with
  | nil => rfl
  | cons member absent _ ih =>
    obtain ⟨f,rfl⟩ := member
    rw [StringFlags.legal,allowed,absent,ih]
    rfl

theorem valid_iff (rx : StringFlags.Literal) :
    rx.valid = true ↔ StringFlags.permits rx.body = true ∧ Admissible rx.codes := by
  rw [StringFlags.Literal.valid,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',unique_iff,and_assoc]
  rfl

theorem conflict {fs : Text} (unicode : fs.contains 117 = true)
    (sets : fs.contains 118 = true) : ¬ Admissible fs := by
  rintro ⟨_,notBoth⟩
  rw [unicode,sets] at notBoth
  cases notBoth

def Standard (r : StringFlags.Realm) := r.heap.node prototype = some origin

theorem standard : Standard initial := StringFlags.pristine.1

theorem absent (f : Flag) : literal.own f.key = none := by cases f <;> rfl

theorem unchanged (ok : Standard r) (codes : Text) : Standard (create r codes).2 :=
  Heap.allocate_preserves ok literal

theorem lookup (ok : Standard r) (codes : Text) (f : Flag) :
    let (i,t) := create r codes
    Search t.heap i f.key 3
      (some ⟨prototype,.accessor (some (reading f)) none false true⟩) :=
  .parent (StringFlags.fresh r codes).2.1 (absent f) rfl
    (.own (unchanged ok codes) (StringFlags.native f))

def Reads (r : StringFlags.Realm) (rx : StringFlags.Literal) (f : Flag) (yes : Bool) :=
  let (i,t) := create r rx.codes
  StringFlags.Allocated r rx i t ∧ Standard t ∧
    Get (StringFlags.getter t.scope) t.heap i f.key (.object i) 3
      (.normal (.primitive (.flag yes)),t.heap)

theorem reads (ok : Standard r) (rx : StringFlags.Literal) (f : Flag) :
    Reads r rx f (rx.codes.contains f.unit) :=
  ⟨StringFlags.allocated r rx,unchanged ok rx.codes,
    StringFlags.flag (StringFlags.fresh r rx.codes).2.2.1 f (lookup ok rx.codes f)⟩

end JsProof.Test262.RegexpFlagAccess
