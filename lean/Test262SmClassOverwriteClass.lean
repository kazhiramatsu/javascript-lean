import Test262SmClassOverwriteSyntax

/-!
Install ordinary, getter and setter members in source order via ValidateAndApplyPropertyDescriptor. Metadata and closure code have separate roles. Each new function keeps its original home identity even after an overwrite.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


structure Slot where
  identity : Nat
  home : Option Nat
  code : Effect

structure Memory where
  result : Nat
  valid : Bool
  slots : List Slot

abbrev World := Heap Memory
def start : World := FunctionNew.base ⟨0,true,[]⟩

def register (h : World) (i : Nat) (p : Option Nat) (e : Effect) : World :=
  {h with extra := {h.extra with slots:=⟨i,p,e⟩::h.extra.slots}}

def lookup (f : Nat) : List Slot → Option Slot
  | [] => none
  | s::ss => if s.identity = f then some s else lookup f ss

def find (h : World) (f : Nat) := lookup f h.extra.slots

theorem registered (h i p e) : find (register h i p e) i = some ⟨i,p,e⟩ := by
  change (if i = i then some _ else lookup i h.extra.slots) = _
  rw [ite_eq_left rfl]

def Method.meta (m : Method) : Entry :=
  ⟨false,m.kind,if m.constructorKey then "constructor" else "method",.empty⟩

def Method.fn (m : Method) := GeneratorMeta.fn 1 m.meta.title m.kind.arity
def Method.key (m : Method) := GeneratorMeta.key m.meta.name
def Method.form (m : Method) := m.kind.request

def pair (h : World) (name : String) :=
  let p := h.nodes.length
  let t := h.allocate (TargetSuper.proto (some 0) (p+1))
  (t.2.allocate (TargetSuper.constructor name 0 1 p)).2

theorem pair_nodes (h : World) (name : String) :
    let p := h.nodes.length
    (pair h name).node p = some (TargetSuper.proto (some 0) (p+1)) ∧
    (pair h name).node (p+1) = some (TargetSuper.constructor name 0 1 p) ∧
    (pair h name).extra = h.extra :=
  ⟨(TargetSuper.materialized TargetSuper.origin name 0 ⟨h.nodes,()⟩).2.2.1,
    (TargetSuper.materialized TargetSuper.origin name 0 ⟨h.nodes,()⟩).2.2.2.1,rfl⟩

def place (p : Nat) (h : World) (m : Method) : Option World := do
  guard (m.kind ≠ .generator)
  let a := h.allocate m.fn
  let (.normal _,u) ← Properties.applyOne .object a.2 p m.key (m.form a.1) | none
  pure (register u a.1 (some p) m.body)

def Placed (p : Nat) (h : World) (m : Method) (z : World) :=
  m.kind ≠ .generator ∧
  let a := h.allocate m.fn
  h.node a.1 = none ∧ a.2.node a.1 = some m.fn ∧
  ∃ v u, Properties.Applies .object a.2 p m.key (m.form a.1) (.normal v,u) ∧
    z = register u a.1 (some p) m.body

theorem place_iff {p h m z} : place p h m = some z ↔ Placed p h m z := by
  constructor
  · intro ok
    obtain ⟨_,gate,b⟩ := unpack ok
    obtain ⟨⟨c,t⟩,ran,done⟩ := unpack b
    cases c <;> cases done
    have ok : m.kind ≠ .generator := by
      unfold guard at gate
      split at gate
      · assumption
      · cases gate
    exact ⟨ok,h.allocate_fresh _,h.node_allocate _,_,_,Properties.applyOne_iff.mp ran,rfl⟩
  · rintro ⟨gate,_,_,_,_,installed,rfl⟩
    exact repack (held gate) (repack (Properties.applyOne_iff.mpr installed) rfl)

def placeAll (p : Nat) (h : World) : List Method → Option World
  | [] => some h
  | m::ms => do placeAll p (← place p h m) ms

inductive PlacedAll (p : Nat) : World → List Method → World → Prop
  | nil : PlacedAll p h [] h
  | next : Placed p h m u → PlacedAll p u ms t → PlacedAll p h (m::ms) t

theorem placeAll_iff {p h ms t} : placeAll p h ms = some t ↔ PlacedAll p h ms t := by
  constructor
  · induction ms generalizing h with
    | nil => intro ok; cases ok; exact .nil
    | cons m ms ih =>
      intro ok
      obtain ⟨_,run,rest⟩ := unpack ok
      exact .next (place_iff.mp run) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next one _ ih => exact repack (place_iff.mpr one) ih

end JsProof.Test262.SmClassOverwrite
