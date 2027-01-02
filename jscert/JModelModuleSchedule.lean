import JModelModuleTraversalTrace
import Test262ModuleSchedule

/-!
Replay the effects of every started or resumed dependency in the exact
order in which its body ran. The entry's comparison uses the final
string or dense log, with no assumption of an acyclic import graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalSchedule
open Test262 Test262.ModuleSchedule
open TraversalVisit (Sources Bodies)
open Flow (System)
open ModuleTraversal (World Trace)
variable {S W Q R : Type} {reader : System S Q R} {s : S}
  {p : ModuleSchedule.Program} {files : List Modules.File}

theorem bodies_iff {fs bs} : Bodies reader s Read.body fs bs ↔ Read.Bodies fs bs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons head _ ih => exact .cons (ModuleRead.read_iff.mp head).1 ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons head _ ih => exact .cons (ModuleRead.read_iff.mpr ⟨head,rfl⟩) ih

theorem sources_iff {array : Bool} :
    Sources reader s (Read.root array) Read.body ModuleSchedule.Program.mk files p ↔
    Read.Reads array files p := by
  constructor
  · rintro ⟨_,_,_,_,rfl,head,tail,rfl⟩
    exact .graph (ModuleRead.read_iff.mp head).1 (bodies_iff.mp tail)
  · intro h
    cases h with
    | graph head tail =>
      exact ⟨_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨head,rfl⟩,bodies_iff.mpr tail,rfl⟩

def MatchLog (s : Log) : Expect → Prop
  | .text text => s.text = some text
  | .array xs => s.entries = some xs

theorem match_iff {h : Log} {e : Expect} : MatchLog h e ↔ Matches h e := by
  cases e with
  | text => exact ⟨fun x => .text x,by intro x; cases x; assumption⟩
  | array => exact ⟨fun x => .array x,by intro x; cases x; assumption⟩

def Logged (sys : System Log Q R) (p : ModuleSchedule.Program) (h : Log) (tr : Trace) :=
  ∃ t, TraversalTrace.Before sys (ModuleSchedule.action p) p.name h tr t ∧
    MatchLog t p.root.expected

theorem log_iff {sys : System Log Q R} {h tr} : Logged sys p h tr ↔ Observes p h tr := by
  constructor
  · rintro ⟨t,⟨before,rfl,run⟩,result⟩
    induction before generalizing h with
    | nil =>
      cases TraversalTrace.empty.mp run
      exact .stop (match_iff.mp result)
    | cons pair tail ih =>
      obtain ⟨x,i⟩ := pair
      obtain ⟨u,head,rest⟩ := TraversalTrace.cons.mp run
      exact .next head (ih rest)
  · intro h
    induction h with
    | stop m => exact ⟨_,⟨[],rfl,TraversalTrace.empty.mpr rfl⟩,match_iff.mpr m⟩
    | next head _ ih =>
      obtain ⟨t,⟨tail,rfl,run⟩,result⟩ := ih
      exact ⟨t,⟨_::tail,rfl,TraversalTrace.cons.mpr ⟨_,head,run⟩⟩,result⟩

def GraphObservation (sys : System (World × W) Q R) (s : W) (log : System Log Q R)
    (array : Bool) (files : List Modules.File) : Prop :=
  ∃ p r, Sources sys (ModuleTraversal.first {},s) (Read.root array) Read.body
    ModuleSchedule.Program.mk files p ∧ ModuleSourceBinding.unique files = true ∧
    Modules.Links (db p.code) p.name .ready ∧ Traversal.Static sys s p.code p.name r ∧
    Logged log p {} r.last.trace

theorem file (sys : System (World × W) Q R) (s : W) (log : System Log Q R) {array : Bool} :
    ModuleSchedule.Pass array files ↔ GraphObservation sys s log array files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,r,h⟩
    exact ⟨p,r,sources_iff.mpr h.reads,h.names,h.linked,Traversal.static_iff.mpr h.order,
      log_iff.mpr h.log⟩
  · rintro ⟨p,r,source,names,link,walk,log⟩
    exact ⟨p,r,sources_iff.mp source,names,link,Traversal.static_iff.mp walk,log_iff.mp log⟩

end JsProof.JSCert.Registered.TraversalSchedule
