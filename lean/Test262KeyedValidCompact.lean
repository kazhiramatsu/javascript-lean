import Test262KeyedValidSegments

/-!
One structural derivation for each repeated Map or Set block. The
byte spelling and token sequence come from the same constructors.
Whitespace variants retain the original per-slice kernel parser.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Compact
open Segments (Item Test Observes decode check next join observes)

/-- A lexical term with one spelling and one projection to the existing
atom grammar. No unchecked arbitrary string can occupy a name slot. -/
structure Line where
  spelling : String
  atoms : List KeyedTable.Read.Atom

def Line.concat (l r : Line) := Line.mk (l.spelling ++ r.spelling) (l.atoms ++ r.atoms)
local infixr:65 " <+> " => Line.concat

def word (s : String) : Line := ⟨s,[.word s]⟩
def space : Line := ⟨" ",[]⟩
def indent : Line := ⟨"  ",[]⟩
def lf : Line := ⟨"\n",[]⟩
def dot : Line := ⟨".",[.dot]⟩
def semi : Line := ⟨";",[.semi]⟩
def comma : Line := ⟨", ",[.comma]⟩
def assign : Line := ⟨" = ",[.eq]⟩
def zero : Line := ⟨"0",[.decimal 0]⟩
def one : Line := ⟨"1",[.decimal 1]⟩
def parens (e : Line) : Line := (⟨"(",[.lp]⟩ : Line) <+> e <+> ⟨")",[.rp]⟩
def dense (e : Line) : Line := (⟨"[",[.lb]⟩ : Line) <+> e <+> ⟨"]",[.rb]⟩

def statement (e : Line) := indent <+> e <+> semi <+> lf

def pair (k : String) := dense (word k <+> comma <+> word k)

def constructor (x k : String) (map : Bool) : Line :=
  let rhs := if map then word "Map" <+> parens (dense (pair k))
             else word "Set" <+> parens (pair k)
  statement (word "const" <+> space <+> word x <+> assign <+> word "new" <+> space <+> rhs)

def member (x p : String) := word x <+> dot <+> word p

def same (e v : Line) := statement (member "assert" "sameValue" <+> parens (e <+> comma <+> v))

def size (x : String) (v : Line) := same (member x "size") v

def query (x name k v : String) := same (member x name <+> parens (word k)) (word v)

def remove (x k : String) := statement (member x "delete" <+> parens (word k))

def mapSequence (x k : String) : Line :=
  let observed := size x one <+> query x "has" k "true" <+> query x "get" k k
  let write := statement (member x "set" <+> parens (word k <+> comma <+> word k))
  observed <+> remove x k <+> size x zero <+> query x "has" k "false" <+> write <+> observed

def setSequence (x k : String) : Line :=
  let inserted := statement (member x "add" <+> parens (word k))
  size x one <+> query x "has" k "true" <+> remove x k <+> size x zero <+>
    inserted <+> query x "has" k "true" <+> size x one

def block (x k : String) (map : Bool) : Line :=
  let openBlock : Line := ⟨"{",[.lc]⟩
  let closeBlock : Line := ⟨"}",[.rc]⟩
  let operations := if map then mapSequence x k else setSequence x k
  openBlock <+> lf <+> constructor x k map <+> operations <+> closeBlock <+> semi

theorem map_atoms (x k : String) : (mapSequence x k).atoms = Read.mapSequence x k := rfl

theorem set_atoms (x k : String) : (setSequence x k).atoms = Read.setSequence x k := rfl

theorem map_grammar (x k : String) : (block x k true).atoms =
    [.lc,.word "const",.word x,.eq,.word "new",.word "Map",.lp,.lb,.lb,.word k,.comma,
      .word k,.rb,.rb,.rp,.semi] ++ Read.mapSequence x k ++ ([.rc,.semi] : List KeyedTable.Read.Atom) := rfl

theorem set_grammar (x k : String) : (block x k false).atoms =
    [.lc,.word "const",.word x,.eq,.word "new",.word "Set",.lp,.lb,.word k,.comma,
      .word k,.rb,.rp,.semi] ++ Read.setSequence x k ++ ([.rc,.semi] : List KeyedTable.Read.Atom) := rfl

structure Pattern where
  owner : String
  input : String
  isMap : Bool
  newline : Bool
  blank : Bool
  deriving Repr, Lean.ToExpr

def Pattern.text (p : Pattern) :=
  let base := (block p.owner p.input p.isMap).spelling
  if p.newline then if p.blank then base ++ "\n\n" else base ++ "\n" else base

def Pattern.safe (p : Pattern) :=
  Realm.available p.owner && Realm.available p.input && decide (p.input ≠ p.owner)

def Pattern.item (p : Pattern) : Item :=
  .test (.full ⟨if p.isMap then .map else .set,p.input⟩)

/-- This untrusted hint only proposes a structural derivation. A bad
hint cannot survive the exact source and identifier checks. -/
def hint (s : String) : Option Pattern := do
  let [_,rhs] := s.splitOn "const " | none
  let [x,ctor] := rhs.splitOn " = new " | none
  let (map,args) ← match ctor.splitOn "[[" with
    | [_,a] => some (true,a)
    | _ => do
      let [_,a] := ctor.splitOn "[" | none
      pure (false,a)
  let k::_ := args.splitOn ", " | none
  let p : Pattern := ⟨x,k,map,s.endsWith "\n",s.endsWith "\n\n"⟩
  guard (p.safe && p.text == s)
  return p

inductive Recognized : String → Item → Prop
  | scanned : decode s = some i → Recognized s i
  | formatted (p : Pattern) : p.safe = true → Recognized p.text p.item

structure Piece where
  raw : String
  item : Item
  valid : Recognized raw item

def literal (s : String) (i : Item) (ok : decode s = some i) : Piece :=
  ⟨s,i,.scanned ok⟩

def formatted (p : Pattern) (ok : p.safe = true) : Piece :=
  ⟨p.text,p.item,.formatted p ok⟩

theorem names {p : Pattern} (ok : p.safe = true) :
    Realm.available p.owner = true ∧ Realm.available p.input = true ∧ p.input ≠ p.owner := by
  obtain ⟨ids,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨owner,input⟩ := Bool.and_eq_true_iff.mp ids
  exact ⟨owner,input,of_decide_eq_true ne⟩

theorem recognized_gap {s : String} (ok : Recognized s .gap) : decode s = some .gap := by
  cases ok with
  | scanned ok => exact ok

theorem recognized_declaration {s : String} {d : Declaration} (ok : Recognized s (.decl d)) :
    decode s = some (.decl d) := by
  cases ok with
  | scanned ok => exact ok

inductive Checked (choose : Choices) : Scope → Bool → List String → Prop
  | done : Checked choose g true []
  | gap : Recognized s .gap → Checked choose g seen ss → Checked choose g seen (s::ss)
  | decl : Recognized s (.decl d) → Realm.available d.name = true → read g d.name = none →
      Initialized choose g d.init (v.value choose) →
      Checked choose ((d.name,v)::g) false ss → Checked choose g false (s::ss)
  | test : Recognized s (.test b) → read g b.input = some v → Observes (v.value choose) b →
      Checked choose g true ss → Checked choose g seen (s::ss)

theorem verified {pieces : List Piece} {g : Scope} {seen : Bool}
    (ok : check g seen (pieces.map Piece.item) = true) (choose : Choices) :
    Checked choose g seen (pieces.map Piece.raw) := by
  induction pieces generalizing g seen with
  | nil =>
    change seen = true at ok
    cases ok;exact .done
  | cons piece rest ih =>
    obtain ⟨s,item,decode⟩ := piece
    rw [List.map_cons,check] at ok
    dsimp only at ok
    cases pair : next g seen item with
    | none => rw [pair] at ok;cases ok
    | some z =>
      obtain ⟨t,h⟩ := z
      rw [pair] at ok
      have tail := ih ok
      cases item with
      | gap => cases pair;exact .gap decode tail
      | decl d =>
        obtain ⟨_,first,more⟩ := unpack pair
        obtain ⟨_,inited,done⟩ := unpack more
        obtain ⟨_,fresh,more⟩ := unpack inited
        obtain ⟨_,made,eq⟩ := unpack more
        cases eq;cases done
        have no : seen = false := of_decide_eq_true (guarded first)
        cases no
        obtain ⟨available,absent⟩ := Bool.and_eq_true_iff.mp (guarded fresh)
        exact .decl decode available (Option.isNone_iff_eq_none.mp absent)
          (prepare_sound made choose) tail
      | test b =>
        obtain ⟨v,found,eq⟩ := unpack pair
        cases eq
        exact .test decode found (observes (v.value choose) b) tail

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header parts, effective = script strict (header ++ join parts) ∧
    headerOK header = true ∧ ∀ choose, Checked choose [] false parts

theorem passBoth {src header body : String} {pieces : List Piece}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (source : body = join (pieces.map Piece.raw))
    (checked : check [] false (pieces.map Piece.item) = true)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨header,_,congrArg (script mode) (bind.trans (congrArg (header ++ ·) source)),
    comment,verified checked⟩


end Compact
end JsProof.Test262.KeyedValid
