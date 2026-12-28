import Test262RegExpBorrowRealm

/-! Installing exec or test as an own method, through Object.prototype,
or copying it to a lexical binding. A primitive is boxed for method
lookup only. The unboxed original remains the call receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrow
open Objects
open Values (Datum)
open RegExpCursor (Method)
open StringScripts (World proto getter)
open RegExpMatch (resolve Resolved resolved)
open RegExpMatchReject (put written)

inductive Subject where
  | detached
  | ordinary
  | math
  | hoisted
  | boxed (d : Datum)
  | primitive (d : Datum)
  deriving Lean.ToExpr

def Subject.refs : Subject → List RegExpMatch.Lookup
  | .ordinary | .primitive _ => base
  | .math => RegExpBorrow.math
  | _ => []

def Subject.create : Subject → Option (Objects.Value × World)
  | .detached => some (.undef,initial)
  | .ordinary => some (StringScripts.fresh initial (proto 0))
  | .math => some (.object RegExpOperand.mathId,initial)
  | .hoisted => some (StringScripts.fresh initial (proto RegExpIterator.functionPrototype))
  | .boxed d => StringScripts.simple (.boxed (.datum d)) initial
  | .primitive d => some (.primitive d,initial)

def Subject.place : Subject → Objects.Value → Option ObjectId
  | .detached,_ => none
  | .primitive _,_ => some 0
  | _,.object i => some i
  | _,_ => none

def install (m : Method) (h : World) : Option ObjectId → Option World
  | none => some h
  | some i => put h i m.target.1 (.object m.target.2)

def Installed (m : Method) (h : World) (holder : Option ObjectId) (t : World) :=
  match holder with
  | none => h = t
  | some i => Objects.Set getter h i m.target.1 (.object m.target.2)
      (.object i) 3 (.normal true,t)

theorem installed (ok : install m h holder = some t) : Installed m h holder t := by
  cases holder with
  | none => exact Option.some.inj ok
  | some => exact written ok

def box (h : World) : Objects.Value → Option (ObjectId × World)
  | .object i => some (i,h)
  | .symbol _ => none
  | .primitive d => do
    let _ ← StringScripts.wrapperPrototype (.primitive d)
    let (.object i,t) ← StringScripts.simple (.boxed (.datum d)) h | none
    return (i,t)

def access (m : Method) (h : World) (v : Objects.Value) : Option ObjectId → Option World
  | none => some h
  | some _ => do
    let (i,t) ← box h v
    let (.normal (.object fn),u) ← get getter t i m.target.1 v 3 | none
    if fn = m.target.2 then some u else none

def Accessed (m : Method) (h : World) (v : Objects.Value) (holder : Option ObjectId)
    (u : World) :=
  match holder with
  | none => h = u
  | some _ => ∃ i t, box h v = some (i,t) ∧
      Get getter t i m.target.1 v 3 (.normal (.object m.target.2),u)

theorem accessed (ok : access m h v holder = some u) : Accessed m h v holder u := by
  cases holder with
  | none => exact Option.some.inj ok
  | some j =>
    rw [access] at ok
    obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,w⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | typeError | throwValue => cases done
    | normal value =>
      cases value with
      | symbol | primitive => cases done
      | object fn =>
        change (if fn = m.target.2 then some w else none) = some u at done
        split at done
        next eq => subst fn;cases done;exact ⟨i,t,made,get_iff.mpr hit⟩
        next => cases done

def setup (m : Method) (x : Subject) : Option (Objects.Value × World) := do
  let (v,h) ← x.create
  if resolve h (x.refs ++ source m) then
    let holder := x.place v
    let t ← install m h holder
    let u ← access m t v holder
    return (v,u)
  else none

def Bound (m : Method) (x : Subject) (v : Objects.Value) (u : World) :=
  ∃ h t, x.create = some (v,h) ∧ Resolved h (x.refs ++ source m) ∧
    Installed m h (x.place v) t ∧ Accessed m t v (x.place v) u

theorem bound (ok : setup m x = some (v,u)) : Bound m x v u := by
  obtain ⟨⟨a,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next yes =>
    obtain ⟨t,write,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,read,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨h,t,made,resolved yes,installed write,accessed read⟩
  next => cases rest

end JsProof.Test262.RegExpBorrow
