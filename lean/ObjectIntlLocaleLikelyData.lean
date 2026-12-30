import ObjectIntlLocaleLikely

/-!
Projection of CLDR release-49 common/supplemental/likelySubtags.xml.
Only call sites enumerated by the parser use sample. A result for another
table requires agreement on the exact candidate keys for that case, including
negative lookups. The projection does not describe other lookups.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLikely
open LocaleDirection (Tag Maximal)

def simple : String → Option Maximal
  | "aa"  => some ⟨"aa","Latn","ET"⟩
  | "aae" => some ⟨"aae","Latn","IT"⟩
  | "ar"  => some ⟨"ar","Arab","EG"⟩
  | "bg"  => some ⟨"bg","Cyrl","BG"⟩
  | "cs"  => some ⟨"cs","Latn","CZ"⟩
  | "de"  => some ⟨"de","Latn","DE"⟩
  | "en"  => some ⟨"en","Latn","US"⟩
  | "es"  => some ⟨"es","Latn","ES"⟩
  | "hak" => some ⟨"hak","Hans","CN"⟩
  | "he"  => some ⟨"he","Hebr","IL"⟩
  | "hi"  => some ⟨"hi","Deva","IN"⟩
  | "hsn" => some ⟨"hsn","Hans","CN"⟩
  | "hy"  => some ⟨"hy","Armn","AM"⟩
  | "hyw" => some ⟨"hyw","Armn","AM"⟩
  | "it"  => some ⟨"it","Latn","IT"⟩
  | "jbo" => some ⟨"jbo","Latn","001"⟩
  | "pap" => some ⟨"pap","Latn","CW"⟩
  | "ro"  => some ⟨"ro","Latn","RO"⟩
  | "ru"  => some ⟨"ru","Cyrl","RU"⟩
  | "th"  => some ⟨"th","Thai","TH"⟩
  | "uz"  => some ⟨"uz","Latn","UZ"⟩
  | "zh"  => some ⟨"zh","Hans","CN"⟩
  | "und" => some ⟨"en","Latn","US"⟩
  | _ => none

def sample (t : Tag) : Option Maximal :=
  match t.writing,t.region with
  | none,none => simple t.language
  | s,r =>
    match t.language,s,r with
    | "en", some "Shaw", none => some ⟨"en","Shaw","GB"⟩
    | "und", none, some "419" => some ⟨"es","Latn","419"⟩
    | "und", none, some "AT" => some ⟨"de","Latn","AT"⟩
    | "und", none, some "CW" => some ⟨"pap","Latn","CW"⟩
    | "und", none, some "RO" => some ⟨"ro","Latn","RO"⟩
    | "und", some "Cyrl", none => some ⟨"ru","Cyrl","RU"⟩
    | "und", some "Cyrl", some "RO" => some ⟨"bg","Cyrl","RO"⟩
    | "und", some "Thai", none => some ⟨"th","Thai","TH"⟩
    | "zh", none, some "TW" => some ⟨"zh","Hant","TW"⟩
    | "zh", some "Hant", none => some ⟨"zh","Hant","TW"⟩
    | _,_,_ => none

def Relevant (d : Table) (t : Tag) : Prop :=
  ∀ k ∈ probes (clean t), d k = sample k

theorem sameAdd {d t} (agree : Relevant d t) : add d t = add sample t := by
  rw [add,add,addClean,addClean]
  have same : (probes (clean t)).findSome? d = (probes (clean t)).findSome? sample := by
    unfold Relevant at agree
    generalize probes (clean t) = xs at agree ⊢
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.findSome?_cons,List.findSome?_cons,agree x (.head _),ih (fun _ h => agree _ (.tail _ h))]
  rw [same]

def Agrees (d : Table) (t : Tag) :=
  Relevant d t ∧ ∀ m, add sample t = some m → ∀ r ∈ trials m, Relevant d r

theorem consistent (t : Tag) : Agrees sample t :=
  ⟨fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem sameShrink {d : Table} {m : Maximal} (agree : ∀ t ∈ trials m, Relevant d t) :
    shrink d m = shrink sample m := by
  unfold shrink
  generalize trials m = xs at agree ⊢
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [List.find?_cons,List.find?_cons,sameAdd (agree t (.head _))]
    cases decEq (add sample t) (some m) with
    | isTrue same => rw [decide_eq_true same]
    | isFalse miss => rw [decide_eq_false miss]; exact ih (fun _ h => agree _ (.tail _ h))

theorem sameOp {d : Table} {t} (a : Agrees d t) (op : Operation) :
    applyOp d t op = applyOp sample t op := by
  cases op with
  | printed => rfl
  | maximum => rw [applyOp,applyOp,maximize,maximize,sameAdd a.1]
  | minimum =>
    rw [applyOp,applyOp,minimize,minimize,sameAdd a.1]
    cases m : add sample t with
    | none => rfl
    | some v =>
      change shrink d v = _
      exact sameShrink (a.2 v m)

end JsProof.Objects.Intl.LocaleLikely
