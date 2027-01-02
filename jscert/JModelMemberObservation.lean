import JModelMemberProperty

/-!
First establish the new own descriptor on the unchanged receiver.
Only then read it, preserving both the name and the expected result.
A getter inherited higher up the chain cannot intercept this read.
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

def observe (fire : Dispatcher ObjectBox.State Q R) (id : Objects.ObjectId) (key : Text) :
    Option Query → Plan World Q R Unit
  | none => .done ()
  | some q =>
    (require (decide (q.property = key))).bind fun _ =>
      normal (read fire id q.property) fun v => require (decide (v = q.expected))

theorem observed (ok : Dispatches sys fire MemberIdentifier.calls) {v : V} {o : Objects.Object}
    (node : h.node id = some o) (own : o.own (.string key) = some (.fresh v)) :
    Runs sys (observe fire id key query) h () t ↔ Observed h id key query ∧ h = t := by
  cases query with
  | none =>
    rw [observe,Observed,Runs.done_iff,and_iff_right rfl,true_and]
  | some q =>
    rw [observe,Runs.bind_iff,Observed]
    constructor
    · rintro ⟨⟨⟩,_,before,rest⟩
      obtain ⟨eq,rfl⟩ := require_iff.mp before
      have same := of_decide_eq_true eq
      obtain ⟨_,_,hit,check⟩ := normal_iff.mp rest
      obtain ⟨exactValue,rfl⟩ := require_iff.mp check
      cases of_decide_eq_true exactValue
      have result := (read_iff ok).mp hit
      refine ⟨⟨same,_,result⟩,?_⟩
      rw [same] at result
      exact (unchanged node own result).2.symm
    · rintro ⟨⟨same,u,hit⟩,rfl⟩
      have eq := (unchanged node (key := q.property) (by rw [same]; exact own) hit).2
      cases eq
      exact ⟨(),_,require_iff.mpr ⟨decide_eq_true same,rfl⟩,normal_iff.mpr
        ⟨_,_,(read_iff ok).mpr hit,require_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

def inspect (fire : Dispatcher ObjectBox.State Q R) (f : MemberIdentifier.Frame) :
    Plan World Q R Unit :=
  .read fun h =>
    match f.selected,h.node f.id with
    | some key,some o =>
      (require (decide (o.own (.string key) = some (.fresh f.rhs)))).bind fun _ =>
        observe fire f.id key f.query
    | _,_ => .blocked "missing member location"

def Located (f : MemberIdentifier.Frame) (h : World) :=
  ∃ name o, f.index f.heap = some (.normal (.primitive (.text name)),f.heap) ∧
    h.node f.id = some o ∧ o.own (.string name) = some (.fresh f.rhs) ∧
    Observed h f.id name f.query

theorem inspected (ok : Dispatches sys fire MemberIdentifier.calls) :
    Runs sys (inspect fire f) h () t ↔ Located f h ∧ h = t := by
  rw [inspect,Runs.read_iff]
  constructor
  · intro run
    cases a : f.selected with
    | none => rw [a] at run; cases run
    | some name =>
      cases b : h.node f.id with
      | none => rw [a,b] at run; cases run
      | some o =>
        rw [a,b] at run
        obtain ⟨⟨⟩,_,check,rest⟩ := Runs.bind_iff.mp run
        obtain ⟨yes,rfl⟩ := require_iff.mp check
        have slot := of_decide_eq_true yes
        obtain ⟨seen,rfl⟩ := (observed ok b slot).mp rest
        exact ⟨⟨name,o,selection.mp a,b,slot,seen⟩,rfl⟩
  · rintro ⟨⟨name,o,a,b,slot,seen⟩,rfl⟩
    rw [selection.mpr a,b]
    exact Runs.bind_iff.mpr ⟨(),_,require_iff.mpr ⟨decide_eq_true slot,rfl⟩,
      (observed ok b slot).mpr ⟨seen,rfl⟩⟩

end JsProof.JSCert.Registered.MemberWrite
