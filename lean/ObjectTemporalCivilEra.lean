import ObjectTemporalCivilDate

/-!
Intl Era and MonthCode §4.1.1, Tables 1 and 2. Japanese transition
dates use the CLDR calendar data. The era used for reading a date
can differ from the input era used to translate a year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.Civil

structure Era where
  name : String
  year : Int
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Eras where
  | absent | single (name : String) | paired (epoch before : String)
  | ethiopic | japanese
  deriving Repr, DecidableEq, Lean.ToExpr

def System.eras : System → Eras
  | .iso | .chinese | .dangi => .absent
  | .fixed .gregory => .paired "ce" "bce"
  | .fixed .japanese => .japanese
  | .fixed .buddhist => .single "be"
  | .fixed .roc => .paired "roc" "broc"
  | .fixed .indian => .single "shaka"
  | .fixed .coptic | .hebrew => .single "am"
  | .fixed .ethioaa => .single "aa"
  | .fixed .ethiopic => .ethiopic
  | .fixed .civil | .fixed .tbla | .umalqura => .paired "ah" "bh"
  | .fixed .persian => .single "ap"

def pair (epoch before : String) (y : Int) : Era :=
  if y > 0 then ⟨epoch,y⟩ else ⟨before,1-y⟩

def Place.since (p : Place) (y : Int) (m d : Nat) : Bool :=
  decide (p.year > y ∨ (p.year = y ∧ (p.month > m ∨ (p.month = m ∧ p.day ≥ d))))

def Place.japanese (p : Place) : Era :=
  if p.since 2019 5 1 then ⟨"reiwa",p.year-2018⟩
  else if p.since 1989 1 8 then ⟨"heisei",p.year-1988⟩
  else if p.since 1926 12 25 then ⟨"showa",p.year-1925⟩
  else if p.since 1912 7 30 then ⟨"taisho",p.year-1911⟩
  else if p.year ≥ 1873 then ⟨"meiji",p.year-1867⟩
  else pair "ce" "bce" p.year

def Eras.read (e : Eras) (p : Place) : Option Era :=
  match e with
  | .absent => none
  | .single x => some ⟨x,p.year⟩
  | .paired e b => some (pair e b p.year)
  | .ethiopic => some (if p.year > 0 then ⟨"am",p.year⟩ else ⟨"aa",p.year+5500⟩)
  | .japanese => some p.japanese

def Eras.toYear (e : Eras) (a : String) (n : Int) : Option Int :=
  match e with
  | .absent => none
  | .single x => if a = x then some n else none
  | .paired x y =>
    if a = x ∨ (x = "ce" ∧ a = "ad") then some n
    else if a = y ∨ (y = "bce" ∧ a = "bc") then some (1-n)
    else none
  | .ethiopic => if a = "am" then some n else if a = "aa" then some (n-5500) else none
  | .japanese =>
    match a with
    | "reiwa" => some (n+2018)
    | "heisei" => some (n+1988)
    | "showa" => some (n+1925)
    | "taisho" => some (n+1911)
    | "meiji" => some (n+1867)
    | "ce" | "ad" => some n
    | "bce" | "bc" => some (1-n)
    | _ => none

theorem reiwa (p : Place) (after : p.since 2019 5 1) :
    Eras.japanese.read p = some ⟨"reiwa",p.year-2018⟩ := by
  unfold Eras.read Place.japanese
  rw [ite_eq_left after]

theorem heisei (p : Place) (after : p.since 1989 1 8) (before : p.since 2019 5 1 = false) :
    Eras.japanese.read p = some ⟨"heisei",p.year-1988⟩ := by
  unfold Eras.read Place.japanese
  rw [before,ite_eq_right Bool.false_ne_true,ite_eq_left after]

end JsProof.Objects.Temporal.Civil
