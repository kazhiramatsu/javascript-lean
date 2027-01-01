import FlowClassPrivateObserve
import FlowClassDeclare
import Test262ClassPrivateMembersInstall

/-! Allocate the class before the receiver. The public check function
    supplies the lexical owner of the private slot used by this script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateMembers.MemberFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V)
open Flow (Runs)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

def enter (p : Program) : ProgramStep Address :=
  normal (declaration 4 p.decl) fun _ =>
  normal (make 4 "C") fun i =>
  fetch (fun h => Classes.publicMethod h i p.member.checkName) fun check =>
  fetch (fun h => Classes.lookup check h.extra.functions) fun code =>
  let addr : Address := ⟨i,code.owner,"m"⟩
  fetch (fun h => Classes.findSlot h addr) fun slot =>
  choose (p.member.select slot) fun id =>
  fetch (fun h => Classes.lookup id h.extra.functions) fun worker =>
  if worker.owner = code.owner ∧ worker.body = p.member.body ∧ code.body = p.tail then
    .done addr
  else .blocked "unexpected class member body"

theorem enter_iff {p a h} : Runs machine (enter p) Classes.empty a h ↔ Installed p a h := by
  rw [enter,normal_iff]
  constructor
  · rintro ⟨⟨⟩,_,cls,more⟩
    obtain ⟨_,_,constructed,more⟩ := normal_iff.mp more
    obtain ⟨_,method,more⟩ := fetch_iff.mp more
    obtain ⟨_,code,more⟩ := fetch_iff.mp more
    obtain ⟨_,slot,more⟩ := fetch_iff.mp more
    obtain ⟨_,selected,more⟩ := choose_iff.mp more
    obtain ⟨_,worker,last⟩ := fetch_iff.mp more
    split at last
    · rename_i ok
      cases last
      cases Member.select_iff.mp selected
      exact ⟨_,_,_,_,_,(declaration_iff _ _).mp cls,(make_iff _ _).mp constructed,
        method,code,rfl,rfl,slot,worker,ok⟩
    · cases last
  · rintro ⟨_,_,_,_,_,cls,constructed,method,code,owner,label,slot,worker,ok⟩
    refine ⟨(),_,(declaration_iff _ _).mpr cls,normal_iff.mpr ⟨_,_,
      (make_iff _ _).mpr constructed,fetch_iff.mpr ⟨_,method,fetch_iff.mpr ⟨_,code,?_⟩⟩⟩⟩
    dsimp only
    rw [owner]
    have eq : (⟨a.receiver,a.owner,"m"⟩ : Address) = a := by rw [← label]
    rw [eq]
    refine fetch_iff.mpr ⟨_,slot,choose_iff.mpr ⟨_,Member.select_iff.mpr rfl,
      fetch_iff.mpr ⟨_,worker,?_⟩⟩⟩
    rw [owner] at ok
    rw [ite_eq_left ok]
    exact .done

end JsProof.Test262.ClassPrivateMembers.MemberFlow
