import ObjectIntlCanonicalTag
import ObjectIntlLocaleKind

/-!
Read primary language, script, region and the complete suffix separately.
A usable tail is empty or the one supported Unicode extension. A failed
necessary-condition check excludes all tags even outside this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LanguageId
open Values (Text)
open Options (ascii)
open Language (parts)
open Canonical (admitted upper)

structure Entry where
  language : Text
  script : Option Text := none
  region : Option Text := none
  tail : List Text := []
  deriving Repr, Lean.ToExpr, DecidableEq

def separate (test : Text → Bool) : List Text → Option Text × List Text
  | [] => (none,[])
  | w::ws => if test w then (some w,ws) else (none,w::ws)

def parse (s : Text) : Entry :=
  let (lang,all) := parts s
  let (sc,rest) := separate Language.script all
  let (r,tail) := separate Language.region rest
  ⟨lang,sc,r,tail⟩

def calendar := ["u","ca","gregory"].map ascii

def tailOK (ws : List Text) := decide (ws = [] ∨ ws = calendar)

def opt (test : Text → Bool) (v : Option Text) := v.all test

def Entry.valid (e : Entry) :=
  Language.language e.language && opt Language.script e.script &&
    opt Language.region e.region && tailOK e.tail

def Entry.subtags (e : Entry) := e.script.toList ++ e.region.toList ++ e.tail

theorem split (test : Text → Bool) (xs : List Text) :
    (separate test xs).1.toList ++ (separate test xs).2 = xs := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [separate]; cases test x <;> rfl

theorem parsed (s : Text) :
    (parse s).language = (parts s).1 ∧ (parse s).subtags = (parts s).2 := by
  refine ⟨rfl,?_⟩
  let ws := (parts s).2
  let xs := (separate Language.script ws).2
  change (separate Language.script ws).1.toList ++ (separate Language.region xs).1.toList ++
    (separate Language.region xs).2 = ws
  rw [List.append_assoc,split,split]

structure Grammar (e : Entry) : Prop where
  name : Language.language e.language = true
  spelling : ∀ s, e.script = some s → Language.script s = true
  country : ∀ s, e.region = some s → Language.region s = true
  extension : e.tail = [] ∨ e.tail = calendar

theorem grammar {e} (ok : Entry.valid e = true) : Grammar e := by
  rw [Entry.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1.1,?_,?_,of_decide_eq_true ok.2⟩
  · intro s found
    have present := ok.1.1.2
    rw [found] at present
    exact present
  · intro s found
    have present := ok.1.2
    rw [found] at present
    exact present

def title : Text → Text
  | [] => []
  | u::us => upper u::us

def Entry.render (e : Entry) :=
  e.language ++ Canonical.suffix ((e.script.map title).toList ++
    (e.region.map (List.map upper)).toList ++ e.tail)

inductive Key where
  | language | script | region
  deriving Repr, Lean.ToExpr, DecidableEq

def Key.kind : Key → LocaleOptions.Kind
  | .language => .language
  | .script => .script
  | .region => .region

def Key.name (k : Key) := k.kind.name

def put (e : Entry) (k : Key) : Option Text → Entry
  | none => e
  | some t =>
    let lowercase := t.map Language.lower
    match k with
    | .language => {e with language:=lowercase}
    | .script => {e with script:=some lowercase}
    | .region => {e with region:=some lowercase}

theorem tail_unchanged (e k v) : (put e k v).tail = e.tail := by
  cases v <;> cases k <;> rfl

end JsProof.Objects.Intl.LanguageId
