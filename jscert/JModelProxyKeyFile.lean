import JModelProxyKeyOperation

/-! Preserve the entire descriptor-bearing log. Each position in
the expected array can be related to the corresponding key and
optional descriptor in that same final state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}
open Test262.ProxyKeyOrder
open Test262.IntegrityHandler (target proxy trap handler receives)
variable {m : Trap} {i j f : ObjectId} {h t u : World} {k : Key} {fields : Fields}
open TransferVM (Walk)
open ProxyCommit (Command expect)
open Flow (Runs)

inductive Reports : List Event → List Key → Prop where
  | empty : Reports [] []
  | append {k : Key} {f : Option Fields} {es ks} :
      Reports es ks → Reports ((k,f)::es) (k::ks)

theorem reports {events : List Event} {keys : List Key} :
    Reports events keys ↔ events.map Prod.fst = keys := by
  constructor
  · intro witness
    induction witness with
    | empty => rfl
    | append previous ih => rw [List.map_cons,ih]
  · intro eq
    cases eq
    induction events with
    | nil => exact .empty
    | cons e es ih =>
      cases e
      exact .append ih

def nth {B : Type} : List B → Nat → Option B
  | [],_ => none
  | b::_,0 => some b
  | _::bs,n+1 => nth bs n

theorem indexed {events : List Event} {keys : List Key}
    (seen : Reports events keys) {n : Nat} (atKey : nth keys n = some k) :
    ∃ f, nth events n = some (k,f) := by
  induction seen generalizing n with
  | empty => rw [nth] at atKey;cases atKey
  | append prev ih =>
    cases n with
    | zero => cases atKey; exact ⟨_,rfl⟩
    | succ n => exact ih atKey

def Checked (p : Test262.ProxyKeyOrder.Program) :=
  ∃ t, Active p.script t ∧ Reports t.extra p.expected

theorem checked (p : Test262.ProxyKeyOrder.Program) : Verified p ↔ Checked p := by
  constructor
  · rintro ⟨t,done,actual,_⟩
    exact ⟨t,active.mp done,reports.mpr actual⟩
  · rintro ⟨t,run,seen⟩
    have eq : visible t = p.expected := reports.mp seen
    exact ⟨t,active.mpr run,eq,congrArg (List.map element) eq⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {initial : W}
    {src : String} {strict : Bool} :
    Test262.ProxyKeyOrder.Pass strict src ↔
      Accepted sys initial lexAll parse strict src Checked :=
  Series.file checked

end JsProof.JSCert.Registered.ProxyKeySequence
