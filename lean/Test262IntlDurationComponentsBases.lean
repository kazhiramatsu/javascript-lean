import Test262IntlDurationComponentsEnumeration

/-!
For each formatDuration call, enumerate the duration and read the corresponding style and value in source order. The same result list feeds all three list formats. Later writes to dfOpts.style replace the property created by the first iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Digits.Access (Entries)
open Intl.Digits.Access (literal) in
def found (xs : Entries) (k : Axis) (v : Objects.Value) : Bool :=
  decide ((literal xs).own (Intl.Options.field k.name) = some (.fresh v))

open IntlDurationPattern (data value)
open Intl.Options (field ascii)
open Styles (Form ordinary ordered)

def prepared (d : Fields) (m : StyleMap) (p : Axis × Form) :=
  decide (p.2 ∈ ordinary) && found (entries m) p.1 (Styles.text p.2.name) &&
    found (data d) p.1 (.primitive (.number (.ofInt (value d p.1))))

def Retrieved (xs : Entries) (k : Axis) (v : Objects.Value) :=
  ∀ call, Get call (state xs) 1 (field k.name) (.object 1) 2 (.normal v,state xs)

theorem retrieved {xs k v} (ok : found xs k v = true) : Retrieved xs k v :=
  fun _ => ⟨_,.own (o:=Intl.Digits.Access.literal xs) rfl (of_decide_eq_true ok),.data⟩

structure Selected (d : Fields) (m : StyleMap) (p : Axis × Form) : Prop where
  unit : (ascii p.1.name).take ((ascii p.1.name).length-1) = ascii (singular p.1)
  ordinaryStyle : p.2 ∈ ordinary
  style : Retrieved (entries m) p.1 (Styles.text p.2.name)
  argument : Retrieved (data d) p.1 (.primitive (.number (.ofInt (value d p.1))))

theorem selected {d m p} (ok : prepared d m p = true) : Selected d m p := by
  rw [prepared,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨(shortened _).1,ok.1.1,retrieved ok.1.2,retrieved ok.2⟩

def components (d : Fields) (m : StyleMap) :=
  m.map (fun p => standalone d p.1 p.2)

def variant (d : Fields) (m : StyleMap) (xs : Entries) (f : Form) : Trial :=
  ⟨.es,d,assigned xs f,⟨f,components d m⟩⟩

def checkBases (d : Fields) (m : StyleMap) : Entries → List Form → Bool
  | _,[] => true
  | xs,f::fs => verifyTrial (variant d m xs f) &&
      checkBases d m (assigned xs f) fs

inductive Tried (d : Fields) (m : StyleMap) : Entries → List Form → Prop where
  | done : Tried d m xs []
  | step : Changed xs f → PassedTrial (variant d m xs f) →
      Tried d m (assigned xs f) fs → Tried d m xs (f::fs)

theorem tried {d m xs fs} (ok : checkBases d m xs fs = true) : Tried d m xs fs := by
  induction fs generalizing xs with
  | nil => exact .done
  | cons f fs ih =>
    rw [checkBases,Bool.and_eq_true] at ok
    exact .step (update xs f) (successful ok.1) (ih ok.2)

def checkStyle (d : Fields) (m : StyleMap) :=
  decide (m.map Prod.fst = ordered) && m.all (prepared d m) && checkBases d m (entries m) ordinary

structure Iterated (d : Fields) (m : StyleMap) : Prop where
  order : m.map Prod.fst = ordered
  loaded : ∀ p ∈ m, Selected d m p
  stream : Intl.ResultTable.Readable array 1 bases
  comparisons : Tried d m (entries m) ordinary

theorem iterated {d m} (ok : checkStyle d m = true) : Iterated d m := by
  rw [checkStyle,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,?_,forOf.2,tried ok.2⟩
  exact fun p mem => selected ((Values.checked_all ..).mp ok.1.2 p mem)

def checkVaried (d : Fields) (ms : List StyleMap) :=
  shape d ordered && checkEnumeration d && decide (0 < ms.length) && ms.all (checkStyle d)

structure Varied (d : Fields) (ms : List StyleMap) : Prop where
  exactFields : ExactFields d ordered
  sourceOrder : Enumerated d
  calls : 0 < ms.length
  passed : ∀ m ∈ ms, Iterated d m

theorem varied {d ms} (ok : checkVaried d ms = true) : Varied d ms := by
  rw [checkVaried,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨source ok.1.1.1,enumerated ok.1.1.2,ok.1.2,?_⟩
  exact fun m mem => iterated ((Values.checked_all ..).mp ok.2 m mem)

end JsProof.Test262.IntlDurationComponents
