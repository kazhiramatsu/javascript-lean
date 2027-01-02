import JModelMemberObservation

/-!
Preserve the expression value as well as the final heap. An assignment through
a call retains the saved function and receiver. Computed properties use
the captured value of the key, including aliases of method names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MemberWrite
open Test262 Test262.MemberIdentifier
open GeneratorMeta (V)
open Values (Text)
open ObjectBox (World)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff lift atomic require require_iff)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
variable {Q R : Type} {sys : System World Q R} {h t : World}
  {fire : Dispatcher ObjectBox.State Q R} {f : MemberIdentifier.Frame}
  {strict : Bool} {id : Objects.ObjectId} {key : Text} {query : Option Query}

def statement (fire : Dispatcher ObjectBox.State Q R) (strict : Bool)
    (f : MemberIdentifier.Frame) : Plan World Q R V :=
  normal (write fire f strict) fun v =>
    (require (decide (v = f.rhs))).bind fun _ =>
      (inspect fire f).bind fun _ => .done v

theorem statement_iff (ok : Dispatches sys fire MemberIdentifier.calls) {v : V} :
    Runs sys (statement fire strict f) f.heap v t ↔ f.Passed strict t ∧ v = f.rhs := by
  rw [statement,normal_iff]
  constructor
  · rintro ⟨x,_,store,rest⟩
    obtain ⟨⟨⟩,_,result,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := require_iff.mp result
    obtain ⟨⟨⟩,_,check,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨seen,rfl⟩ := (inspected ok).mp check
    have eq := of_decide_eq_true eq
    rw [eq] at store
    exact ⟨⟨(write_iff ok).mp store,seen⟩,eq⟩
  · rintro ⟨⟨store,seen⟩,rfl⟩
    exact ⟨_,_,(write_iff ok).mpr store,Runs.bind_iff.mpr
      ⟨(),_,require_iff.mpr ⟨decide_eq_true rfl,rfl⟩,
        Runs.bind_iff.mpr ⟨(),_,(inspected ok).mpr ⟨seen,rfl⟩,.done⟩⟩⟩

theorem stored (ok : Dispatches sys fire MemberIdentifier.calls) {v : V}
    (run : Runs sys (statement fire strict f) f.heap v t) :
    ∃ k o, ObjectBox.lookup f.heap f.name = some (.object f.id) ∧
      f.index f.heap = some (.normal (.primitive (.text k)),f.heap) ∧
      Objects.Compound.Property.Written CompoundAccess.plain strict f.heap
        (.object f.id,.string k) v (.normal (),t) ∧
      t.node f.id = some o ∧ o.own (.string k) = some (.fresh v) ∧ Observed t f.id k f.query := by
  obtain ⟨ran,rfl⟩ := (statement_iff ok).mp run
  exact ran.written

theorem called (ok : Dispatches sys fire MemberIdentifier.calls) {v : V} {arrow : Objects.ObjectId}
    (run : Runs sys (statement fire strict f) f.heap v t) (target : f.call = some arrow) :
    ObjectBox.lookup f.heap "f" = some (.object arrow) ∧
      f.heap.node arrow = some (MemberIdentifier.callable "f") ∧
      ObjectBox.lookup f.heap f.name = some (.object f.id) :=
  MemberIdentifier.call_receiver ((statement_iff ok).mp run).1 target

end JsProof.JSCert.Registered.MemberWrite
