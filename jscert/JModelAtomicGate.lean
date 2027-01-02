import JModelAsyncMachine
import Test262AtomicAccess

/-!
The typed-array witness is checked before the index expression can run.
Only a successful and in-bounds index gives control to the data operation.
That operation can be any machine program, including a blocked one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AtomicGate
open Test262 Test262.AtomicAccess
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
variable {S A : Type} {s t u : S} {op : AtomicAccess.Op} {x : AtomicAccess.Target}
  {req : AtomicAccess.Request S} {loc : Location} {e : Fault} {result : Except Fault Location}

def check (op : AtomicAccess.Op) (x : AtomicAccess.Target) (req : AtomicAccess.Request S) :
    Code S (Except Fault Location) :=
  match validate op x with
  | none => .done (.error .typeError)
  | some c =>
    .read fun before =>
      let (r,after) := req before
      .write after <| match r with
        | .error err => .done (.error err)
        | .ok i =>
          if i < c.count then .done (.ok (c.loc i)) else .done (.error .rangeError)

theorem exact_effect (op : AtomicAccess.Op) (x : AtomicAccess.Target) (req : AtomicAccess.Request S) (s : S) :
    effect (check op x req) s = some (access op x req s) := by
  rw [check,access]
  cases validate op x with
  | none => rfl
  | some c =>
    rw [effect]
    obtain ⟨r,t,eq⟩ : ∃ r t, req s = (r,t) := ⟨_,_,rfl⟩
    rw [eq]
    cases r with
    | error => rfl
    | ok i =>
      by_cases bound : i < c.count <;> simp only [effect,bound,ite_true,ite_false]

theorem check_iff : Ends (check op x req) s result t ↔ access op x req s = (result,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,exact_effect,Option.some.injEq]

def perform (op : AtomicAccess.Op) (x : AtomicAccess.Target) (req : AtomicAccess.Request S)
    (k : Location → Code S (Except Fault A)) : Code S (Except Fault A) :=
  (check op x req).bind fun
    | .error f => .done (.error f)
    | .ok address => k address

theorem halts (bad : access op x req s = (.error e,t))
    (k : Location → Code S (Except Fault A)) :
    Ends (perform op x req k) s (.error e) t :=
  AsyncMachine.bind.mpr ⟨_,_,check_iff.mpr bad,AsyncMachine.relation.mpr .done⟩

theorem continues {a : Except Fault A} {k : Location → Code S (Except Fault A)}
    (hit : access op x req s = (.ok loc,t)) :
    Ends (perform op x req k) s a u ↔ Ends (k loc) t a u := by
  rw [perform,AsyncMachine.bind]
  constructor
  · rintro ⟨decision,after,first,rest⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (check_iff.mpr hit) first
    exact rest
  · intro rest
    exact ⟨_,_,check_iff.mpr hit,rest⟩

theorem fixed {view : Objects.TypedArrays.Fixed} {shared : Bool}
    (done : Ends (check op ⟨some view.record,shared⟩ req) s (.ok loc) t) (little : Bool) :
    loc.record = view.record ∧ loc.offset = (view.span little loc.index).start ∧
      loc.offset + view.kind.bytes ≤ view.size :=
  fixed_span (check_iff.mp done) little

end JsProof.JSCert.Registered.AtomicGate
