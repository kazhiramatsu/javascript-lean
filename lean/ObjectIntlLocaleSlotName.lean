import ObjectIntlTagOrderRun

/-!
Unicode language identifiers with at most one ca or co keyword. The
base table has no implicit language aliases. An unsupported tag or
option gives no result and therefore cannot imply abrupt completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Options (ascii)
open LanguageId (Entry)
open TagOrder (prepare guarded)
open Canonical (admitted)

inductive Add where
  | unchanged
  | region (value : Text)
  | calendar (value : Text)
  | collation (value : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Slot where
  root : Entry
  ca : Option Text := none
  co : Option Text := none
  deriving Repr, Lean.ToExpr, DecidableEq

def keyword (name : String) : Option Text → List Text
  | none => []
  | some s => [ascii name,s]

def Slot.tag (x : Slot) :=
  let words := keyword "ca" x.ca ++ keyword "co" x.co
  x.root.render ++ (if words = [] then [] else Canonical.suffix (ascii "u"::words))

def allowed (e : Entry) :=
  admitted e.language (["en","fr","de","jp","zh","ar","fa"].map ascii) &&
    e.script.isNone && e.region.all (fun s => admitted s (["ca","gb","us"].map ascii)) &&
    decide (e.tail = [] ∨ e.tail = [ascii "oxendict"])

def calendar (s : Text) := decide (s = ascii "gregory")
def collation (s : Text) := admitted s (["unihan","zhuyin"].map ascii)

def extension (e : Entry) : List Text → Option Slot
  | [] => some ⟨e,none,none⟩
  | [[117],[99,97],s] => if calendar s then some ⟨e,some s,none⟩ else none
  | [[117],[99,111],s] => if collation s then some ⟨e,none,some s⟩ else none
  | _ => none

def read (s : Text) : Option Slot := do
  let (base,xs) := prepare s
  guard (Strings.allowed s && !Language.rejected s && allowed base)
  extension base xs

structure Read (s : Text) (x : Slot) : Prop where
  string : Strings.allowed s = true
  grammar : Language.Necessary s
  primary : (prepare s).1.language = (Language.parts s).1
  complete : (prepare s).1.subtags ++ (prepare s).2 = (Language.parts s).2
  known : allowed (prepare s).1 = true
  suffix : extension (prepare s).1 (prepare s).2 = some x

theorem read_ok {s x} (ok : read s = some x) : Read s x := by
  obtain ⟨ready,body⟩ := guarded ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ready
  exact ⟨ready.1.1,Canonical.envelope ready.1.2,rfl,TagOrder.concatenated s,ready.2,body⟩

def Add.choose : Add → Option (LocaleOptions.Kind × Text)
  | .unchanged => none
  | .region s => some (.region,s)
  | .calendar s => some (.calendar,s)
  | .collation s => some (.collation,s)

def override (x : Slot) : Add → Slot
  | .unchanged => x
  | .region v => {x with root:=LanguageId.put x.root .region (some v)}
  | .calendar v => {x with ca:=some (v.map Language.lower)}
  | .collation v => {x with co:=some (v.map Language.lower)}

def valid (x : Slot) := allowed x.root && x.ca.all calendar && x.co.all collation

def accepts (a : Add) :=
  a.choose.all fun p => Strings.allowed p.2 && p.1.admits p.2

def construct (s : Text) (a : Add) : Option Slot := do
  let x ← read s
  guard (accepts a && valid (override x a))
  return override x a

theorem carriesRegion (x : Slot) (s : Text) :
    (override x (.region s)).root.region = some (s.map Language.lower) ∧
    (override x (.region s)).root.tail = x.root.tail ∧
    (override x (.region s)).co = x.co ∧ (override x (.region s)).ca = x.ca :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem carriesCollation (x : Slot) (s : Text) :
    (override x (.collation s)).root = x.root ∧
    (override x (.collation s)).co = some (s.map Language.lower) ∧
    (override x (.collation s)).ca = x.ca := ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Intl.LocaleSlot
