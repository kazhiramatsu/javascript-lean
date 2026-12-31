import ObjectIntlTemporalEraFields

/-!
The Script compares UTF-16 prefixes. Connect the observation to
the actual String.prototype.startsWith model with omitted position.
The first field is the November month or a 12-hour afternoon hour.
The range comparison at epoch zero uses an entire shared date block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalEra
open Values (Text Number)
open DatePlain (render Entry)
open Options (ascii)

def starts (text query : Text) :=
  Strings.Search.answer text query .nan .startsWith = .flag true

theorem begins (lead tail : Text) : starts (lead ++ tail) lead := by
  rw [starts,Strings.Search.answer,Strings.Search.nan,Strings.Search.matches_start.mpr
    (show Strings.Occurrence.At (lead ++ tail) lead 0 from by
      rw [Strings.Occurrence.At,Nat.zero_add,List.length_append,List.drop_zero,
        List.take_left]
      exact ⟨Nat.le_add_right ..,rfl⟩)]

def decimal (n : Nat) := (Nat.toDigits 10 n).map Char.toNat
def start : DatePlain.Shape → Entry
  | .time => ⟨.column .hour,decimal ((14+11)%12+1)⟩
  | _ => ⟨.column .month,decimal 11⟩

def head : DatePlain.Shape → Text
  | .time => ascii "2"
  | _ => ascii "11"

theorem clock (s) (tail : List Entry) :
    starts (render (start s :: tail)) (head s) := by
  have exactField : (start s).text = head s := by cases s <;> rfl
  rw [render,exactField]
  exact begins ..

theorem extendsDate (date rest : List Entry) :
    starts (render (date ++ rest)) (render date) := by
  have combined : render (date ++ rest) = render date ++ render rest := by
    induction date with
    | nil => rfl
    | cons e ds ih => rw [List.cons_append,render,render,ih,List.append_assoc]
  rw [combined]
  exact begins ..

def isEra (e : Entry) := decide (e.key.text = ascii "era")
def eraFlag (e : Entry) :=
  isEra e && Strings.Occurrence.test e.text (ascii "A") 0

theorem condition (e : Entry) : eraFlag e = true ↔
    e.key.text = ascii "era" ∧ starts e.text (ascii "A") := by
  rw [eraFlag,Bool.and_eq_true,isEra,decide_eq_true_eq,starts,
    Strings.Search.answer,Strings.Search.nan]
  exact and_congr Iff.rfl ⟨fun h => congrArg Values.Datum.flag h,
    fun h => Values.Datum.flag.inj h⟩

def narrowEra (tail : Text) : Entry := ⟨.column .era,65::tail⟩

theorem found (tail) : eraFlag (narrowEra tail) = true :=
  (condition _).mpr ⟨rfl,begins (ascii "A") tail⟩

end JsProof.Objects.Intl.TemporalEra
