import ObjectStringSingleUnit
import Test262StringCalls
import NumberOrder

/-! Both methods are resolved on their actual primitive receivers.
They each convert the receiver, request the numeric arguments from
left to right, and return without changing the realm. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCharLoop
open Objects
open Values (Text Number Datum)
open Strings.SingleUnit (read)
open StringCalls (initial ops)

def string (s : Text) := Objects.Value.primitive (.text s)
def numeric (i : Int) := Objects.Value.primitive (.number (.ofInt i))

def Methods (x y : Text) :=
  Properties.Method.mk ["String","prototype"] "charAt" "charAt" 1 ∈ Properties.standard "String" ∧
  Properties.Method.mk ["String","prototype"] "substring" "substring" 2 ∈ Properties.standard "String" ∧
  StringCalls.Lookup initial (.position (.one .charAt)) (string x) initial ∧
  StringCalls.Lookup initial (.position (.span .substring)) (string y) initial

theorem methods (x y : Text) : Methods x y :=
  ⟨StringPosition.listed 16 rfl,StringPosition.listed 36 rfl,
    StringCalls.looked rfl,StringCalls.looked rfl⟩

def CharAt (s : Text) (i : Int) (d : Datum) :=
  Strings.Executes ops initial ((Strings.Position.one .charAt).plan (string s) [numeric i])
    ⟨.normal d,initial,[.text (string s) (.normal s),.number (numeric i) (.normal (.ofInt i))]⟩

def Substring (s : Text) (i : Int) (d : Datum) :=
  Strings.Executes ops initial
    ((Strings.Position.span .substring).plan (string s) [numeric i,numeric (i+1)])
    ⟨.normal d,initial,[.text (string s) (.normal s),.number (numeric i) (.normal (.ofInt i)),
      .number (numeric (i+1)) (.normal (.ofInt (i+1)))]⟩

def Tested (x y : Text) (i : Int) :=
  ∃ d e, CharAt x i d ∧ Substring y i e ∧ Harness.strict d e = true

variable {i : Int} {s x y : Text}

theorem literal (ok : Strings.allowed s = true) :
    Strings.toText ops initial (string s) = some (.normal s,initial) := by
  change (if Strings.allowed s then some (Objects.Completion.normal s)
    else none).map (fun c => (c,initial)) = _
  rw [ite_eq_left ok];rfl

theorem charAt (ok : Strings.allowed s = true) (safe : i.natAbs ≤ 2^53) :
    CharAt s i (.text (read s i)) := by
  apply Strings.run_iff.mp
  apply (Strings.point_iff .charAt _ _).mpr
  exact ⟨rfl,s,initial,Number.ofInt i,literal ok,rfl,
    (Strings.SingleUnit.point s safe).symm,rfl⟩

theorem substring (ok : Strings.allowed s = true) (safe : i.natAbs ≤ 2^53)
    (next : (i+1).natAbs ≤ 2^53) : Substring s i (.text (read s i)) := by
  apply Strings.run_iff.mp
  apply (Strings.span_iff .substring (string s)
    (args:=[numeric i,numeric (i+1)]) (v:=numeric (i+1)) rfl).mpr
  exact ⟨rfl,s,initial,Number.ofInt i,initial,Number.ofInt (i+1),literal ok,rfl,rfl,
    congrArg Datum.text (Strings.SingleUnit.segment s safe next).symm,rfl⟩

theorem tested_iff (left : Strings.allowed x = true) (right : Strings.allowed y = true)
    (safe : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53) :
    Tested x y i ↔ read x i = read y i := by
  have a := charAt left safe
  have b := substring right safe next
  constructor
  · rintro ⟨d,e,hit,run,strict⟩
    have one := Strings.deterministic hit a
    have two := Strings.deterministic run b
    cases one
    cases two
    exact Datum.text.inj (of_decide_eq_true strict)
  · intro eq
    exact ⟨_,_,a,b,decide_eq_true (congrArg Datum.text eq)⟩

end JsProof.Test262.StringCharLoop
