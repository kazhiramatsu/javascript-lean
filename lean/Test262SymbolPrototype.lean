import Test262SymbolRegistry
import ObjectLineage

/-! ECMA-262 (2025) §20.4.3. The prototype has no [[SymbolData]].
A wrapper allocated by Object(value) has a slot and inherits the
description accessor and the three methods. The projection keeps the
identifiers from the Symbol constructor and symbol registry model. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.SymbolPrototype
open Objects
open PrimitiveHome (address key)
open Values (Text Number)

inductive Member where
  | description | valueOf | toString | toPrimitive
  deriving Repr, Lean.ToExpr, DecidableEq

def Member.id : Member → ObjectId
  | .description => 24
  | .valueOf => 25
  | .toString => 26
  | .toPrimitive => 27

def Member.key : Member → Key
  | .description => PrimitiveHome.key "description"
  | .valueOf => PrimitiveHome.key "valueOf"
  | .toString => PrimitiveHome.key "toString"
  | .toPrimitive => .symbol Symbols.Constant.toPrimitive.id

def Member.name : Member → Text
  | .description => Assignments.ascii "get description"
  | .valueOf => Assignments.ascii "valueOf"
  | .toString => Assignments.ascii "toString"
  | .toPrimitive => Assignments.ascii "[Symbol.toPrimitive]"

def Member.arity : Member → Nat
  | .toPrimitive => 1
  | _ => 0

def Member.desc (m : Member) : Descriptor :=
  match m with
  | .description => .accessor (some m.id) none false true
  | _ => .data (.object m.id) (decide (m ≠ .toPrimitive)) false true

def Member.fn (m : Member) : Object :=
  {prototype := some (address .current .functionProto), properties :=
    [(PrimitiveHome.key "length",.data (.primitive (.number (Number.ofNat m.arity))) false false true),
     (PrimitiveHome.key "name",.data (.primitive (.text m.name)) false false true)]}

def protoId := address .current .symbolProto

def prototype : Object :=
  {prototype := some (address .current .objectProto), properties :=
    [(key "constructor",PrimitiveHome.link .current .symbol),
     (Member.description.key,Member.description.desc),
     (Member.toString.key,Member.toString.desc),
     (Member.valueOf.key,Member.valueOf.desc),
     (Member.toPrimitive.key,Member.toPrimitive.desc),
     (.symbol Symbols.Constant.toStringTag.id,
       .data (.primitive (.text (Assignments.ascii "Symbol"))) false false true)]}

abbrev Slots := List (ObjectId × SymbolId)
abbrev World := Heap Slots

def initial : World :=
  ⟨Symbols.world.nodes.set protoId prototype ++
    [Member.description.fn,Member.valueOf.fn,Member.toString.fn,Member.toPrimitive.fn],[]⟩

def remember (slots : Slots) (i : ObjectId) : Objects.Value → Slots
  | .symbol s => (i,s) :: slots
  | _ => slots

def realm : Boxing.Realm Slots :=
  ⟨address .current .objectProto,fun _ => some protoId,remember⟩

def slot (h : World) (i : ObjectId) :=
  (h.extra.find? (fun e => e.1 == i)).map Prod.snd

def wrapperId : ObjectId := 28
def wrapper : Object := {prototype := some protoId}

def withBox (s : SymbolId) : World :=
  ⟨initial.nodes ++ [wrapper],[(wrapperId,s)]⟩

theorem constructor (call : Calls Slots) :
    Get call initial (address .current .symbol) (key "prototype")
      (.object (address .current .symbol)) 1 (.normal (.object protoId),initial) :=
  ⟨_,.own (o:=Symbols.constructor .current)
    (d:=.data (.object protoId) false false false) rfl rfl,.data⟩

theorem desc (m : Member) : prototype.own m.key = some m.desc := by cases m <;> rfl

theorem methods (m : Member) : initial.node m.id = some m.fn := by cases m <;> rfl

theorem symbol_box (s : SymbolId) : Boxing.Executes realm initial .call (.symbol s)
    ⟨.normal wrapperId,withBox s,[.box (.symbol s) (.normal wrapperId)]⟩ :=
  Boxing.run_iff.mp rfl

theorem lineage (s : SymbolId) :
    Lineage.objectGet realm initial (.symbol s) =
      some (.normal (.object protoId),withBox s) := rfl

theorem slots (s : SymbolId) : slot (withBox s) wrapperId = some s ∧
    slot (withBox s) protoId = none ∧ slot initial protoId = none := ⟨rfl,rfl,rfl⟩

theorem inherited (s : SymbolId) (m : Member) :
    Search (withBox s) wrapperId m.key 2 (some ⟨protoId,m.desc⟩) :=
  .parent (o:=wrapper) rfl rfl rfl (.own (o:=prototype) rfl (desc m))

theorem method_read (s : SymbolId) (m : Member) (other : m ≠ .description)
    (call : Calls Slots) (this : Objects.Value) :
    Get call (withBox s) wrapperId m.key this 2 (.normal (.object m.id),withBox s) := by
  refine ⟨_,inherited s m,?_⟩
  cases m
  · exact False.elim (other rfl)
  all_goals exact .data

theorem getter (s : SymbolId) (call : Calls Slots) (this : Objects.Value) :
    Get call (withBox s) wrapperId Member.description.key this 2
      (call Member.description.id this [] (withBox s)) :=
  ⟨_,inherited s .description,.getter⟩

theorem no_own_description (s : SymbolId) :
    (withBox s).node wrapperId = some wrapper ∧ wrapper.own Member.description.key = none :=
  ⟨rfl,rfl⟩

end JsProof.Test262.SymbolPrototype
