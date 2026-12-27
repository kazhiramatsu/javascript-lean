import Test262KeyedInsertConstruct

/-!
Resolve Function.prototype.call on the original method before the
receiver and argument expressions. Bad receivers must fail at the
slot check for every possible callback behavior. That condition excludes
a later TypeError masking a mistaken receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base State)
open ObjectBox (World)

structure Var where
  name : String
  kind : Brand
  deriving Repr, Lean.ToExpr

structure Attempt where
  inside : Option Var
  base : Leaf
  op : Keyed.Insert.Op
  receiver : Base
  keyExpr : Leaf
  argument : Argument
  deriving Repr, Lean.ToExpr

inductive Command where
  | bind (v : Var)
  | reject (action : Attempt)
  deriving Repr, Lean.ToExpr

def bindVar (s : State) : Option Var → Option State
  | none => some s
  | some v => do
    let (obj,t) ← KeyedTable.construct s (.direct v.kind) .omit
    return KeyedTable.assign t .mutableVar v.name obj

def Bound (s t : State) : Option Var → Prop
  | none => t = s
  | some v => ∃ obj u, KeyedTable.Constructed s (.direct v.kind) .omit obj u ∧
      t = KeyedTable.assign u .mutableVar v.name obj

abbrev Request := Keyed.Insert.Request

def stage (s : State) (a : Attempt) : Option (Request × State) := do
  let localStore ← bindVar s a.inside
  let (.object id,t) ← KeyedTable.value localStore a.base | none
  let site ← select t id a.op
  KeyedTable.verifyRead t.heap site.id (key "call") (.object KeyedTable.callId)
  let (self,u) ← KeyedTable.base t a.receiver
  let (k,w) ← KeyedTable.value u a.keyExpr
  let (v,z) ← evaluate w a.argument
  return (⟨site.owner,a.op,self,k,v⟩,z)

def Prepared (s : State) (a : Attempt) (q : Request) (z : State) :=
  ∃ locals id t site u w,
    Bound s locals a.inside ∧ KeyedTable.value locals a.base = some (.object id,t) ∧
    Selected t id a.op site ∧
    ClassBoxed.Data t.heap site.id (key "call") (.object KeyedTable.callId) ∧
    KeyedTable.Started t q.receiver u a.receiver ∧ KeyedTable.value u a.keyExpr = some (q.key,w) ∧
    evaluate w a.argument = some (q.argument,z) ∧ q.owner = site.owner ∧ q.op = a.op

def slots (s : State) : Keyed.Slots := fun i => (table s i).map Prod.fst

def incompatible (s : State) (q : Request) :=
  decide (Keyed.slot (slots s) q.receiver ≠ some q.owner.kind)

def Rejected (s : State) (q : Request) :=
  ¬ Keyed.HasSlot (slots s) q.owner.kind q.receiver ∧
    ∀ callable call, Keyed.Insert.Executes (methods callable call) s q
      (Keyed.Insert.error s .receiver)

def restore (s t : State) :=
  {t with heap := {t.heap with extra := {t.heap.extra with locals := s.heap.extra.locals}}}

def run (s : State) : Command → Option State
  | .bind v => bindVar s (some v)
  | .reject a => do
    let (q,t) ← stage s a
    guard (incompatible t q)
    return restore s t

def Step (s z : State) : Command → Prop
  | .bind v => Bound s z (some v)
  | .reject a => ∃ q t, Prepared s a q t ∧ Rejected t q ∧ z = restore s t

variable {s t z : State} {v : Option Var} {a : Attempt} {q : Request}

theorem bound (ok : bindVar s v = some t) : Bound s t v := by
  cases v with
  | none => cases ok; rfl
  | some =>
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    cases done
    exact ⟨_,_,KeyedTable.construct_iff.mp made,rfl⟩

theorem prepared (ok : stage s a = some (q,z)) : Prepared s a q z := by
  obtain ⟨_,localStore,more⟩ := unpack ok
  obtain ⟨⟨v,_⟩,got,more⟩ := unpack more
  cases v <;> try cases more
  obtain ⟨_,selected,more⟩ := unpack more
  obtain ⟨⟨⟩,fn,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,receiver,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,key,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,arg,done⟩ := unpack more
  cases done
  exact ⟨_,_,_,_,_,_,bound localStore,got,select_iff.mp selected,
    KeyedTable.verify_iff.mp fn,KeyedTable.base_iff.mp receiver,key,arg,rfl,rfl⟩

theorem rejected (ok : incompatible t q = true) : Rejected t q := by
  have no : ¬ Keyed.HasSlot (slots t) q.owner.kind q.receiver :=
    fun h => of_decide_eq_true ok (Keyed.has_slot_iff.mpr h)
  exact ⟨no,fun _ _ => .receiver no⟩

theorem step_sound {c : Command} (ok : run s c = some z) : Step s z c := by
  cases c with
  | bind v => exact bound (s := s) (t := z) (v := some v) ok
  | reject =>
    obtain ⟨⟨_,_⟩,input,more⟩ := unpack ok
    obtain ⟨_,invalid,done⟩ := unpack more
    cases done
    exact ⟨_,_,prepared input,rejected (guarded invalid),rfl⟩
end JsProof.Test262.KeyedInsert
