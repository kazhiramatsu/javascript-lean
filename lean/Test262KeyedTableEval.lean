import Test262KeyedTableInvoke

/-!
Expression evaluation distinguishes inability to model a program from
an observable abrupt completion. A rejected weak insertion is the only
abrupt completion admitted by the focused chain rule. No subsequent call
is evaluated on that path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def chain (s : State) (v : V) : List Call → Option (Reply × State)
  | [] => some (.normal v,s)
  | c::cs => do
    let .object id := v | none
    let (out,t) ← call s id c
    match out with
    | .normal w => chain t w cs
    | .typeError => return (.typeError,t)
    | .throwValue _ => none

inductive Chained : State → V → List Call → Reply → State → Prop
  | done : Chained s v [] (.normal v) s
  | next : Called s i c (.normal w) t → Chained t w cs out z →
      Chained s (.object i) (c::cs) out z
  | stop : Called s i c .typeError t → Chained s (.object i) (c::cs) .typeError t

def eval (s : State) (e : Expr) : Option (Reply × State) := do
  let (v,t) ← base s e.base
  chain t v e.calls

def Evaluates (s : State) (e : Expr) (out : Reply) (z : State) :=
  ∃ v t, Started s v t e.base ∧ Chained t v e.calls out z

def normal (s : State) (e : Expr) : Option (V × State) := do
  let (.normal v,t) ← eval s e | none
  return (v,t)

def belongs (s : State) (x : String) (b : Brand) : Option Bool := do
  let i ← bound s x
  let .object p ← ObjectBox.read s.heap (ctor b) (key "prototype") | none
  Lineage.contains s.heap i p

def Belongs (s : State) (x : String) (b : Brand) :=
  ∃ i p, ObjectBox.lookup s.heap x = some (.object i) ∧
    ClassBoxed.Data s.heap (ctor b) (key "prototype") (.object p) ∧
    Lineage.contains s.heap i p = some true ∧ Reach s.heap i p

variable {s t z : State} {v w : V} {e : Expr} {out : Reply} {cs : List Call}
  {x : String} {b : Brand}

theorem chain_iff : chain s v cs = some (out,z) ↔ Chained s v cs out z := by
  constructor
  · intro ok
    induction cs generalizing s v with
    | nil => cases ok;exact .done
    | cons c cs ih =>
      cases v with
      | object id =>
        obtain ⟨⟨reply,_⟩,one,more⟩ := unpack ok
        cases reply with
        | normal _ => exact .next (call_iff.mp one) (ih more)
        | typeError => cases more;exact .stop (call_iff.mp one)
        | throwValue _ => cases more
      | _ => cases ok
  · intro ok
    induction ok with
    | done => rfl
    | next one _ more => exact repack (call_iff.mpr one) more
    | stop one => exact repack (call_iff.mpr one) rfl

theorem eval_iff : eval s e = some (out,z) ↔ Evaluates s e out z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,start,more⟩ := unpack ok
    exact ⟨_,_,base_iff.mp start,chain_iff.mp more⟩
  · rintro ⟨_,_,start,more⟩
    exact repack (base_iff.mpr start) (chain_iff.mpr more)

theorem normal_iff : normal s e = some (v,t) ↔ Evaluates s e (.normal v) t := by
  constructor
  · intro ok
    obtain ⟨⟨reply,_⟩,ran,done⟩ := unpack ok
    cases reply <;> cases done
    exact eval_iff.mp ran
  · intro ok; exact repack (eval_iff.mpr ok) rfl

theorem belongs_iff : belongs s x b = some true ↔ Belongs s x b := by
  constructor
  · intro ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨v,read,ok⟩ := unpack ok
    cases v with
    | object p =>
      exact ⟨_,_,bound_iff.mp found,ClassBoxed.data_iff.mp read,ok,(Lineage.contains_iff ok).mp rfl⟩
    | _ => cases ok
  · rintro ⟨_,_,found,read,ok,_⟩
    exact repack (bound_iff.mpr found) (repack read.1 ok)

theorem Chained.failure (ok : Chained s v cs .typeError t) :
    ∃ u target m args, Invoked u target m args .typeError t ∧
      ∀ i, t.table i = u.table i := by
  induction cs generalizing s v with
  | nil => cases ok
  | cons c cs ih =>
    cases ok with
    | next _ more => exact ih more
    | stop last =>
      obtain ⟨_,_,_,_,_,ran⟩ := last
      exact ⟨_,_,_,_,ran,ran.invalid.2⟩

theorem Evaluates.failure (ok : Evaluates s e .typeError t) :
    ∃ u target m args k v, Invoked u target m args .typeError t ∧
      request args m = some (.store k v) ∧ Keyed.keyFor u.reg target.kind k = none ∧
      ∀ i, t.table i = u.table i := by
  obtain ⟨_,_,_,chain⟩ := ok
  obtain ⟨_,_,_,_,invoked,frame⟩ := chain.failure
  obtain ⟨_,_,req,invalid⟩ := invoked.invalid.1
  exact ⟨_,_,_,_,_,_,invoked,req,invalid,frame⟩
end JsProof.Test262.KeyedTable
