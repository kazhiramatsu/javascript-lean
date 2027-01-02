import JModelAssignLocate

/-! An ordinary Set that returns false (including a proxy refusal) is
a normal internal operation. In every reachable assignment continuation
it produces TypeError immediately. No strictness assumption on the
calling Script or the individual source is required. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.TransferVM
open Objects (Heap ObjectId Key Descriptor)
open Objects.Assign (Ops Request Event Trace Plan Executes)
open Flow (Runs)
open Flow.Linear (Code machine effect runs_iff sequence fetch insist)
open Flow.PropertyTransfer (Handler Handles Execution execution_iff)
variable {S A B : Type} {ops : Ops S} {port : Handler S} {h u t : Heap S}
  {p q : Plan A} {xs ys : List Event} {e : Event} {out : Objects.Completion A}

open Objects.Assign (each toObject copyKey afterOwn copySource copyObject program)

def FromProperty (history : List Event) (key : Key) (v : Objects.Value) :=
  ∃ prev j d, history = prev ++ [.own j key (.normal d),.read j key (.normal v)] ∧
    d.any Descriptor.enumerable = true

def Enforced (history : List Event) : {B : Type} → Request B → (B → Plan A) → Prop
  | _,.write _ key v,k => k false = .typeError ∧ FromProperty history key v
  | _,_,_ => True

inductive Strict : List Event → Plan A → Prop where
  | done {log : List Event} {x : A} : Strict log (.done x)
  | fail {log : List Event} : Strict log .typeError
  | next {log : List Event} {B : Type} {r : Request B} {k : B → Plan A} :
      Enforced log r k → (∀ x, Strict (log ++ [r.record (.normal x)]) (k x)) →
      Strict log (.step r k)

variable {log : List Event}

theorem Strict.bind {k : A → Plan B} (first : Strict log p) (last : ∀ x l, Strict l (k x)) :
    Strict log (p.bind k) := by
  induction first with
  | done => exact last _ _
  | fail => exact .fail
  | @next l D r f guard _ ih =>
    refine .next ?_ ih
    cases r with
    | write i key v =>
      change f false = .typeError ∧ FromProperty l key v at guard
      change (f false).bind k = .typeError ∧ FromProperty l key v
      rw [guard.1]
      exact ⟨rfl,guard.2⟩
    | _ => trivial

theorem all {X : Type} {op : X → Plan Unit}
    (eachOk : ∀ x l, Strict l (op x)) (xs : List X) (log : List Event) :
    Strict log (each op xs) := by
  induction xs generalizing log with
  | nil => exact .done
  | cons x tail ih => exact (eachOk x _).bind (fun _ => ih)

theorem oneKey (i j : ObjectId) (k : Key) (log : List Event) : Strict log (copyKey i j k) := by
  refine .next trivial ?_
  intro d
  rw [afterOwn]
  cases visible : d.any Descriptor.enumerable
  · exact .done
  · refine .next trivial (fun v => .next ⟨rfl,?_⟩ (fun ok => by cases ok <;> constructor))
    exact ⟨log,j,d,List.append_assoc ..,visible⟩

theorem boxed (v : Objects.Value) (log : List Event) : Strict log (toObject v) := by
  cases v with
  | object => exact .done
  | symbol => exact .next trivial (fun _ => .done)
  | primitive d =>
    cases d with
    | undef | null => exact .fail
    | _ => exact .next trivial (fun _ => .done)

theorem oneSource (i : ObjectId) (v : Objects.Value) (log : List Event) :
    Strict log (copySource i v) := by
  have ready : ∀ j l, Strict l (copyObject i j) :=
    fun j _ => .next trivial (fun keys => all (oneKey i j) keys _)
  cases v with
  | object j => exact ready j log
  | symbol id => exact (boxed (.symbol id) log).bind ready
  | primitive d =>
    have go := (boxed (.primitive d) log).bind ready
    cases d with
    | undef | null => exact .done
    | _ => exact go

theorem enforced (target sources) : Strict [] (program target sources) :=
  (boxed target []).bind fun i l => (all (oneSource i) sources l).bind fun _ _ => .done

theorem Prefix.enforced (past : Prefix port h p xs t q) (guard : Strict log p) :
    Strict (log ++ xs) q := by
  induction past generalizing log with
  | empty => rw [List.append_nil]; exact guard
  | more _ _ ih =>
    cases guard with
    | next _ all =>
      have later := ih (all _)
      rw [List.append_assoc] at later
      exact later

theorem Prefix.write {target sources i k v} {k' : Bool → Plan Objects.Value}
    (past : Prefix port h (program target sources) xs u (.step (.write i k v) k')) :
    k' false = .typeError ∧ FromProperty xs k v := by
  cases past.enforced (TransferVM.enforced target sources) with
  | next yes _ => exact yes

theorem refused {target sources i k v} {out : Objects.Completion Objects.Value}
    (ok : Handles ops port)
    (run : Execution port h (program target sources)
      ⟨out,t,xs ++ .write i k v (.normal false) :: ys⟩) :
    ∃ live k', Prefix port h (program target sources) xs live (.step (.write i k v) k') ∧
      Runs machine (port (.write i k v)) live (.normal false) t ∧
      k' false = .typeError ∧ out = .typeError ∧ ys = [] := by
  obtain ⟨live,post,k',before,hit,rest⟩ := write.mp ((locate ok).mp run)
  have stop := before.write.1
  change Execution port post (k' false) ⟨out,t,ys⟩ at rest
  rw [stop,execution_iff ok] at rest
  cases rest
  exact ⟨_,_,before,hit,stop,rfl,rfl⟩

end JsProof.JSCert.Registered.TransferVM
