import ObjectIntlSpeedInput

/-!
Locale data boundary. Labels are BMP UTF-16 units. The optional
prefix and suffix gaps remain parameters for Japanese and Traditional
Chinese. The comparison cases never need English singular except for
an independent one-unit probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Speed
open Values (Text)
open Sign (Site Parts part)
open Options (ascii)
structure Spacing where
  before : Text := []
  after : Text := []
  deriving Repr, DecidableEq, Lean.ToExpr

structure Frame where
  head : Text
  gaps : Spacing
  tail : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def field (kind : String) (s : Text) : Parts := if s = [] then [] else [part kind s]

def Frame.left (f : Frame) := field "unit" f.head ++ field "literal" f.gaps.before
def Frame.right (f : Frame) := field "literal" f.gaps.after ++ field "unit" f.tail

def Frame.showParts (f : Frame) (number : Parts) := f.left ++ number ++ f.right
def join (ps : Parts) : Text := ps.flatMap Prod.snd

def compact (after unit : Text) : Frame := ⟨[],⟨[],after⟩,unit⟩
def gap : Text := [32]
def perHour := ascii "km/h"

def labels (s : Site) (u : UnitName) (w : Width) (x : Sample) (spaces : Spacing) : Frame :=
  match u,s,w with
  | .meter,_,.long => compact gap (if x.singular then ascii "meter" else ascii "meters")
  | .meter,_,.short => compact gap [109]
  | .meter,_,.narrow => compact [] [109]
  | .speed,.de,.long => compact gap (ascii "Kilometer pro Stunde")
  | .speed,.de,_ => compact gap perHour
  | .speed,.en,.long =>
    compact gap (if x.singular then ascii "kilometer per hour" else ascii "kilometers per hour")
  | .speed,.en,.short => compact gap perHour
  | .speed,.en,.narrow => compact [] perHour
  | .speed,.ko,.long => ⟨[49884,49549],⟨gap,[]⟩,[53420,47196,48120,53552]⟩
  | .speed,.ko,_ => compact [] perHour
  | .speed,.ja,.long => ⟨[26178,36895],spaces,[12461,12525,12513,12540,12488,12523]⟩
  | .speed,.ja,_ => compact spaces.after perHour
  | .speed,.zh,.long => ⟨[27599,23567,26178],spaces,[20844,37324]⟩
  | .speed,.zh,_ => compact spaces.after [20844,37324,47,23567,26178]

def parts (s : Site) (u : UnitName) (w : Width) (x : Sample) (spaces : Spacing) :=
  (labels s u w x spaces).showParts (x.numeral s)

def rendered (s : Site) (u : UnitName) (w : Width) (x : Sample) (spaces : Spacing) :=
  join (parts s u w x spaces)

theorem fixedWidth (k s) : (field k s).length ≤ 1 := by
  unfold field
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem Frame.limit (f : Frame) : f.left.length ≤ 2 ∧ f.right.length ≤ 2 := by
  unfold left right
  rw [List.length_append,List.length_append]
  exact ⟨Nat.add_le_add (fixedWidth _ _) (fixedWidth _ _),Nat.add_le_add (fixedWidth _ _) (fixedWidth _ _)⟩

theorem bounded (s u w x sp) : (parts s u w x sp).length ≤ 8 := by
  unfold parts Frame.showParts
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Frame.limit _).1 (small _ _)) (Frame.limit _).2

theorem values (ps : Parts) : (ps.map Prod.snd).flatten = join ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [List.map_cons,List.flatten_cons,ih];rfl

theorem joined (s u w x sp) :
    ((parts s u w x sp).map Prod.snd).flatten = rendered s u w x sp := values _

end JsProof.Objects.Intl.Speed
