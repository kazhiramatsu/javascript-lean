import JModelDateEditBirth

/-!
Perform the actual argument conversions selected by the method's
formal arity, then commit a single edit. An invalid date may yield NaN
without a store. Successful numeric conversions preserve the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateWrite
open Test262 Test262.DateSetter Objects Objects.Dates
open DateRealm (Holds Created)
open DateTable (Table Wrote Read)
open DateStatic (Ready)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {S : Type} {r : Table} {fn i j k : ObjectId} {w t u z : World S}
  {e old v out last : Epoch} {m : Method} {ns : List Epoch} {b : Birth}
  {q : DateSetter.Row} {xs ys rows : List DateSetter.Row}

variable {a : Edit} {args : List Objects.Value} {c : Objects.Completion (List Epoch)}

theorem scalar {x : Objects.Value} {result : Objects.Completion Epoch}
    (call : numeric x w = some (result,t)) : w = t := by
  cases x with
  | primitive d =>
    cases d with
    | number n =>
      rw [numeric] at call
      cases conv : fromNumber n with
      | none => rw [conv] at call; cases call
      | some => rw [conv] at call; cases call; rfl
    | _ => cases call <;> rfl
  | _ => cases call

theorem unmoved (ev : Converts numeric args w c t) : w = t := by
  induction ev with
  | done => rfl
  | error call | abrupt call => exact scalar call
  | more call _ later => exact (scalar call).trans later

def arguments (m : Method) (ns : List Epoch) :
    Code (World S) (Objects.Completion (List Epoch)) :=
  .action (convert numeric (supplied m (ns.map Epoch.value))) "unsupported numeric conversion"

theorem arguments_iff :
    Runs machine (arguments m ns) w c t ↔ Converts numeric (supplied m (ns.map Epoch.value)) w c t :=
  Runs.action_iff.trans ⟨converted,Converts.eval⟩

def commit (m : Method) (i : ObjectId) (e : Epoch) (ns : List Epoch) :
    Code (World S) Epoch :=
  require (m.arity ≠ 0) <|
    (arguments m ns).bind fun
    | .normal vs => fetch (edit m e vs) fun a => .read fun h => .write (a.after h i) (.done a.result)
    | _ => .blocked "a numeric date argument must return normally"

theorem call_iff (slot : w.internal i = some e) :
    Runs machine (commit m i e ns) w out t ↔
    Update m numeric w i (ns.map Epoch.value) (.normal out) t := by
  rw [commit,require_iff]
  constructor
  · rintro ⟨arity,rest⟩
    obtain ⟨got,b,eval,applyEdit⟩ := Runs.bind_iff.mp rest
    cases got with
    | normal vs =>
      obtain ⟨a,editOk,done⟩ := fetching.mp applyEdit
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp done))
      exact .normal slot arity (arguments_iff.mp eval) editOk
    | _ => cases applyEdit
  · intro update
    cases update with
    | normal found arity calls edited =>
      cases slot.symm.trans found
      exact ⟨arity,Runs.bind_iff.mpr
        ⟨_,_,arguments_iff.mpr calls,fetching.mpr ⟨_,edited,.read (.write .done)⟩⟩⟩

theorem outcome (slot : w.internal i = some e)
    (ran : Update m numeric w i (ns.map Epoch.value) (.normal out) t) :
    ∃ a : Edit, t = a.after w i ∧ out = a.result ∧ t.internal i = some (a.slot e) ∧
      ∀ j, j ≠ i → t.internal j = w.internal j := by
  cases ran with
  | @normal old keyEdit a post found _ calls _ =>
    cases slot.symm.trans found
    cases unmoved calls
    exact ⟨a,rfl,rfl,a.updated slot,(a.frame w i).2.1⟩

end JsProof.JSCert.Registered.DateWrite
