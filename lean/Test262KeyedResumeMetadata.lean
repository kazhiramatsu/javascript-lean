import Test262KeyedResumeRead
import Test262KeyedShapeHelper

/-!
Property checks use the actual prototype of a newly constructed
Map or Set iterator. Read the Symbol.toStringTag value first, then
probe the exact descriptor, including attempted write and deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResumeMetadata
open Values Objects
open GeneratorMeta (V key unpack guarded Probe ascii)
open KeyedIterator (State View nextId iterProto)
open KeyedTable (Brand verifyRead verify_iff)
open KeyedTable.Read (take text word label)
open KeyedResume (Spawned spawn spawn_iff initial tagKey)
open ObjectBox (World)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedResume.lexAll

inductive Subject where
  | tag (expected : Text)
  | nextField (field : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  brand : Brand
  form : Option View
  subject : Subject
  probe : Probe
  deriving Repr, Lean.ToExpr

def parse (t : Tokens) : Option Program := do
  let (name,t) ← word (← take [.word "var"] t)
  guard (name == "MapIteratorProto" || name == "SetIteratorProto")
  let t ← take [.eq,.word "Object",.dot,.word "getPrototypeOf",.lp,.word "new"] t
  let (b,t) ← KeyedResume.Read.collection t
  let (form,t) ← KeyedResume.Read.factory (← take [.lp,.rp] t)
  let t ← take [.rp,.semi] t
  if let some u := take [.word "assert",.dot,.word "sameValue",.lp] t then
    let (s,u) ← text u
    let u ← label (← take [.comma,.word name,.lb,.word "Symbol",.dot,.word "toStringTag",.rb] u)
    let u ← take [.semi,.word "verifyProperty",.lp,.word name,.comma,.word "Symbol",.dot,
      .word "toStringTag"] u
    return ⟨b,form,.tag s,← KeyedShape.Read.probe u⟩
  let (k,t) ← text (← take [.word "verifyProperty",.lp,.word name,.dot,.word "next",.comma] t)
  guard (decide (k = ascii "length" ∨ k = ascii "name"))
  return ⟨b,form,.nextField k,← KeyedShape.Read.probe t⟩

def examine (h : World) (p : Program) : Option Unit :=
  let owner := iterProto p.brand
  match p.subject with
  | .tag expected => do
    verifyRead h owner tagKey (.primitive (.text expected))
    KeyedShape.verify h owner tagKey p.probe
  | .nextField field => do
    verifyRead h owner (key "next") (.object (nextId p.brand))
    KeyedShape.verify h (nextId p.brand) (.string field) p.probe

def Examined (h : World) (p : Program) :=
  let owner := iterProto p.brand
  match p.subject with
  | .tag expected =>
    ClassBoxed.Data h owner tagKey (.primitive (.text expected)) ∧
      KeyedShape.Verified h owner tagKey p.probe
  | .nextField field =>
    ClassBoxed.Data h owner (key "next") (.object (nextId p.brand)) ∧
      KeyedShape.Verified h (nextId p.brand) (.string field) p.probe

def run (p : Program) : Option Unit := do
  let (.object id,a) ← KeyedTable.construct initial.data (.direct p.brand) .omit | none
  let (i,b) ← spawn {initial with data := a} id p.form
  let (.normal (.object proto),h) ← Lineage.objectGet ObjectBox.realm b.data.heap (.object i) | none
  guard (decide (proto = iterProto p.brand))
  examine h p

def verify (p : Program) := (run p).isSome

def Passed (p : Program) := ∃ id a i b h,
  KeyedTable.Constructed initial.data (.direct p.brand) .omit (.object id) a ∧
  Spawned {initial with data := a} id p.form i b ∧
  Lineage.objectGet ObjectBox.realm b.data.heap (.object i) =
    some (.normal (.object (iterProto p.brand)),h) ∧ Examined h p

theorem examined {p : Program} {h : World} (ok : examine h p = some ()) : Examined h p := by
  unfold examine Examined at *
  dsimp only at *
  cases pick : p.subject <;> rw [pick] at ok <;>
    obtain ⟨_,look,hit⟩ := unpack ok <;>
    exact ⟨verify_iff.mp look,KeyedShape.verified hit⟩

theorem sound {p : Program} (yes : verify p = true) : Passed p := by
  have ok : run p = some () := by
    cases eq : run p with
    | none => rw [verify,eq] at yes;cases yes
    | some x => cases x;rfl
  obtain ⟨⟨v,_⟩,made,rest⟩ := unpack ok
  cases v with
  | object id =>
    obtain ⟨⟨_,_⟩,it,rest⟩ := unpack rest
    obtain ⟨⟨answer,_⟩,get,rest⟩ := unpack rest
    cases answer with
    | normal value =>
      cases value with
      | object owner =>
        obtain ⟨_,check,done⟩ := unpack rest
        have eq : owner = iterProto p.brand := of_decide_eq_true (guarded check)
        subst owner
        exact ⟨_,_,_,_,_,KeyedTable.construct_iff.mp made,spawn_iff.mp it,get,examined done⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,sound yes⟩

end JsProof.Test262.KeyedResumeMetadata
