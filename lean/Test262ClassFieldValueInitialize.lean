import Test262ClassFieldValueInput

/-!
Class methods are installed before static fields. Public and private
fields retain source order within each static or instance phase. The
object for the instance phase comes from ordinary base construction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

def Item.install (s : State) (item : Item) : Option State := do
  match item.member with
  | .method name body =>
    let target := s.home item.stat
    let (value,t) := spawn s item.stat false target name ⟨false,[],body⟩
    definePublic t target name (.data value true false true)
  | .field hidden name input =>
    let i ← s.receiver item.stat
    let (v,t) ← evaluate s item.stat hidden i name input
    write t hidden i name v

def Installed (s : State) (item : Item) (u : State) : Prop :=
  match item.member with
  | .method name body =>
    let target := s.home item.stat
    let (value,t) := spawn s item.stat false target name ⟨false,[],body⟩
    Public t target name (.data value true false true) u
  | .field hidden name input =>
    ∃ i v t, s.receiver item.stat = some i ∧
      Evaluated s item.stat hidden i name input v t ∧ Written t hidden i name v u

def install (s : State) : List Item → Option State
  | [] => some s
  | item::rest => (item.install s).bind fun t => install t rest

inductive Sequence : State → List Item → State → Prop where
  | done (s) : Sequence s [] s
  | next {s item t rest u} : Installed s item t → Sequence t rest u → Sequence s (item::rest) u

def Program.methods (p : Program) := p.members.filter Item.method

def Program.fields (stat : Bool) (p : Program) :=
  p.members.filter fun x => !x.method && x.stat == stat

def Program.make (p : Program) (s : State) : Option State := do
  if !p.construct then return s
  let (i,t) ← ClassDefault.base .empty s.heap [] s.cls.ctor
  install {s with heap := t,instanceId := some i} (p.fields false)

def Made (p : Program) (s t : State) :=
  if p.construct then
    ∃ i u, ClassDefault.Built .empty s.heap [] s.cls.ctor i u ∧
      Sequence {s with heap := u,instanceId := some i} (p.fields false) t
  else t = s

def Program.prepare (p : Program) : Option State := do
  let (cls,h) ← ClassStatic.blank ObjectBox.initial "C"
  let s ← install ⟨cls,h,none,[],[]⟩ p.methods
  p.make (← install s (p.fields true))

def Prepared (p : Program) (u : State) :=
  ∃ cls h s t, ClassStatic.blank ObjectBox.initial "C" = some (cls,h) ∧
    Sequence ⟨cls,h,none,[],[]⟩ p.methods s ∧ Sequence s (p.fields true) t ∧ Made p t u

variable {p : Program} {s t : State} {x : Item} {xs : List Item}

theorem item_iff : x.install s = some t ↔ Installed s x t := by
  unfold Item.install Installed
  cases x.member with
  | method => exact public_iff
  | field =>
    constructor
    · intro ok
      obtain ⟨i,receiver,next⟩ := unpack ok
      obtain ⟨⟨v,u⟩,ran,done⟩ := unpack next
      exact ⟨i,v,u,receiver,evaluate_iff.mp ran,write_iff.mp done⟩
    · rintro ⟨_,_,_,receiver,ran,wrote⟩
      exact repack receiver (repack (evaluate_iff.mpr ran) (write_iff.mpr wrote))

theorem install_iff : install s xs = some t ↔ Sequence s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done _
    · intro ok;cases ok;rfl
  | cons x rest ih =>
    constructor
    · intro ok
      obtain ⟨_,first,next⟩ := unpack ok
      exact .next (item_iff.mp first) (ih.mp next)
    · intro ok
      cases ok with
      | next first rest => exact repack (item_iff.mpr first) (ih.mpr rest)

theorem make_iff : p.make s = some t ↔ Made p s t := by
  unfold Program.make Made
  cases p.construct with
  | false =>
    constructor
    · intro eq;cases eq;rfl
    · rintro rfl;rfl
  | true =>
    constructor
    · intro ok
      obtain ⟨⟨i,u⟩,made,rest⟩ := unpack ok
      exact ⟨i,u,ClassDefault.built_iff.mp made,install_iff.mp rest⟩
    · rintro ⟨_,_,made,ran⟩
      exact repack (ClassDefault.built_iff.mpr made) (install_iff.mpr ran)

theorem prepare_iff : p.prepare = some s ↔ Prepared p s := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,start,ok⟩ := unpack ok
    obtain ⟨_,methods,ok⟩ := unpack ok
    obtain ⟨_,fields,last⟩ := unpack ok
    exact ⟨_,_,_,_,start,install_iff.mp methods,install_iff.mp fields,make_iff.mp last⟩
  · rintro ⟨_,_,_,_,start,methods,fields,made⟩
    exact repack start (repack (install_iff.mpr methods)
      (repack (install_iff.mpr fields) (make_iff.mpr made)))
end JsProof.Test262.ClassFieldValue
