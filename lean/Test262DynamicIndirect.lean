import Test262DynamicIndirectRead

/-!
Two nested dynamic imports have different referrers. The first namespace exposes the second import's promise directly, while the nested fulfillment supplies the final comparison. The caller returns the final observer promise. Both successful and failed observations retain separate $DONE arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIndirect
open Values
open Modules (File)
open Objects.Assign (bind_some_iff)
open DynamicArgument (guard_ok)

structure Trial where
  caller : Program
  first : Export
  state : Extended
  second : DynamicArgument.Namespace
  deriving Repr

def Trial.claim (q : Trial) : DynamicArgument.Claim := ⟨"default",q.caller.expected⟩

def Trial.passed (q : Trial) := q.claim.agrees q.second

def evaluate (root middle leaf : File) : Option Trial := do
  let p ← script false root.source
  guard ((DynamicArgument.host root.name middle).valid middle.name)
  guard (decide (Modules.Parse.ascii p.path = some middle.name))
  let path ← body middle.source
  guard (decide (Modules.Parse.ascii path = some leaf.name))
  guard (decide (leaf.name ≠ root.name))
  let x : Export := ⟨middle.name,path⟩
  let s ← link p.path x
  let m ← DynamicArgument.load middle.name leaf
  guard (decide (ModuleLive.get m.slots ⟨leaf.name,ModuleLive.namespaceKey⟩ =
    some (.value (.space leaf.name))))
  let .value (.scalar _) ← m.read "default" | none
  return ⟨p,x,s,m⟩

structure Graph (strict : Bool) (root middle leaf : File) (q : Trial) : Prop where
  scriptText : Parsed strict root.source q.caller
  rootReady : (DynamicArgument.host root.name middle).valid middle.name = true
  rootSpecifier : Modules.Parse.ascii q.caller.path = some middle.name
  defaultBody : body middle.source = some q.first.nested
  name : q.first.name = middle.name
  nestedSpecifier : Modules.Parse.ascii q.first.nested = some leaf.name
  distinct : leaf.name ≠ root.name
  issued : Issued q.caller.path q.first q.state
  second : DynamicArgument.Loaded middle.name leaf q.second
  namespaceObject : ModuleLive.get q.second.slots ⟨leaf.name,ModuleLive.namespaceKey⟩ =
    some (.value (.space leaf.name))
  actual : ∃ d, q.second.read "default" = some (.value (.scalar d))

theorem graph {root middle leaf q} (ok : evaluate root middle leaf = some q) (strict : Bool) :
    Graph strict root middle leaf q := by
  unfold evaluate at ok
  obtain ⟨p,src,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,ready,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨path,nested,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,second,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,different,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,run,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,last,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,ns,ok⟩ := bind_some_iff.mp ok
  obtain ⟨answer,actual,ok⟩ := bind_some_iff.mp ok
  cases answer with
  | raised => cases ok
  | value v =>
    cases v with
    | callable | globalObject | space => cases ok
    | scalar d =>
      cases ok
      exact ⟨both src strict,guard_ok ready,of_decide_eq_true (guard_ok first),nested,rfl,
        of_decide_eq_true (guard_ok second),of_decide_eq_true (guard_ok different),linked run,
        DynamicArgument.loaded last,of_decide_eq_true (guard_ok ns),d,actual⟩

def client (q : Trial) (t : Timing) : Option Report := do
  let .promise id ← q.state.read q.first | none
  drive t id q.passed

theorem Graph.completed {strict root middle leaf q}
    (h : Graph strict root middle leaf q) (t : Timing) :
    ∃ r, client q t = some r ∧ Trace t q.passed r := by
  obtain ⟨r,steps,done⟩ := trace t q.passed
  refine ⟨r,?_,done⟩
  unfold client
  exact bind_some_iff.mpr ⟨_,h.issued.exported,steps⟩

theorem Graph.actual_value {strict root middle leaf q}
    (h : Graph strict root middle leaf q) :
    ∃ d, q.second.read "default" = some (.value (.scalar d)) ∧
      (q.passed = true ↔ d = q.caller.expected) := by
  obtain ⟨d,read⟩ := h.actual
  refine ⟨d,read,?_⟩
  unfold Trial.passed DynamicArgument.Claim.agrees
  dsimp only [Trial.claim]
  rw [read]
  exact Harness.same_iff _ _

theorem Graph.wrong_value {strict root middle leaf q}
    (h : Graph strict root middle leaf q) (bad : q.passed = false) (t : Timing) :
    ∃ r, client q t = some r ∧ r.notices = [[.testError 0]] ∧ r.state.unhandled = [] := by
  obtain ⟨r,steps,done⟩ := h.completed t
  rw [bad] at done
  exact ⟨r,steps,done.last.observed,done.last.handled⟩

def check : List File → Bool
  | [root,middle,leaf] => match evaluate root middle leaf with
    | some q => q.passed
    | none => false
  | _ => false

structure Completed (strict : Bool) (root middle leaf : File) (q : Trial) : Prop where
  resolved : Graph strict root middle leaf q
  value : q.second.read "default" = some (.value (.scalar q.caller.expected))
  callbacks : ∀ t, ∃ r, client q t = some r ∧ Trace t true r

def Pass (strict : Bool) (files : List File) :=
  ∃ root middle leaf q, files = [root,middle,leaf] ∧ Completed strict root middle leaf q

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | [_,_] | _::_::_::_::_ => cases ok
  | [root,middle,leaf] =>
    rw [check] at ok
    cases cert : evaluate root middle leaf with
    | none => rw [cert] at ok; cases ok
    | some q =>
      rw [cert] at ok
      change q.passed = true at ok
      have h := graph cert strict
      refine ⟨root,middle,leaf,q,rfl,h,DynamicArgument.Claim.observed
        (c := q.claim) (m := q.second) ok,?_⟩
      intro t
      have report := h.completed t
      rw [ok] at report
      exact report

theorem Completed.success {strict root middle leaf q}
    (h : Completed strict root middle leaf q) (t : Timing) :
    ∃ r, client q t = some r ∧ r.main = .promise 3 ∧
      r.notices = [[.scalar .undef]] ∧ r.state.unhandled = [] ∧ r.state.queue = [] := by
  obtain ⟨r,run,traceOk⟩ := h.callbacks t
  exact ⟨r,run,traceOk.last.main,traceOk.last.observed,traceOk.last.handled,traceOk.last.idle⟩

end JsProof.Test262.DynamicIndirect
