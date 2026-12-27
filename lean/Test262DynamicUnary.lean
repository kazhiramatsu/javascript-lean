import Test262DynamicUnaryScript

/-!
The explicit host policy rejects each of the eight named requests with a fresh error. This profile is a diagnostic and supplies no clean execution certificate. It observes the same Script result, settled slots and number of residual rejections for every permutation of all eight replies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUnary
open Values
open DynamicActive (Tasks)
open Objects.Assign (bind_some_iff)

def ids : List Nat := requests.map (·.id)

def path (i : Nat) : Text :=
  match requests.drop i with
  | x :: _ => x.name
  | [] => []

theorem paths {item} (inLog : item ∈ requests) :
    path item.id = item.name ∧ item.attributes = [] := by
  have check : requests.all (fun x => decide (path x.id = x.name ∧ x.attributes = [])) = true := rfl
  exact of_decide_eq_true ((checked_all _ _).mp check item inLog)

theorem eight : ids = [0,1,2,3,4,5,6,7] := rfl

def unsubscribed (s : Tasks) (i : Nat) : Bool :=
  match s.lookup i with
  | some (.pending []) => true
  | _ => false

theorem allocated : ready awaiting ids := by
  intro i member
  have check : ids.all (unsubscribed awaiting) = true := rfl
  have val := (checked_all _ _).mp check i member
  unfold unsubscribed at val
  split at val
  · assumption
  · cases val

theorem independent {x y : Nat} (ne : x ≠ y) : error x ≠ error y := by
  intro eq
  have same := Async.Value.object.inj (Async.Outcome.rejected.inj eq)
  exact ne (Nat.succ.inj same)

structure Unhandled (order : List Nat) (t : Tasks) : Prop where
  orderOk : order.Perm ids
  replies : DynamicActive.deliver awaiting (order.map (reply path)) = some t
  rejection : ∀ i ∈ ids, t.lookup i = some (.settled (error i))
  last : t.lookup 7 = some (.settled (error 7))
  events : t.unhandled = order.reverse
  count : t.unhandled.length = 8
  cleanQueue : t.queue = []
  distinct : t.fresh = 8

theorem issue_order (order : List Nat) (h : order.Perm ids) :
    ∃ t, Unhandled order t := by
  obtain ⟨t,done,seen,all,count⟩ := any_order path allocated (by decide) order h
  have last : 7 ∈ ids := by
    rw [eight]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  exact ⟨t,h,done,all,all _ last,seen.events.trans (List.append_nil _),count,
    seen.queue,seen.fresh⟩

theorem no_clean {order t} (h : Unhandled order t) : t.unhandled ≠ [] := by
  intro empty
  have count := h.count
  rw [empty] at count
  cases count

inductive Kind where
  | unary

def check : List Modules.File → Bool
  | [file] => (script false file.source).any (fun p => decide (p.2 = operands))
  | _ => false

structure Observed (strict : Bool) (file : Modules.File) (b : Binding) : Prop where
  input : Parsed strict file.source b
  run : execute strict b (initial b) operands = some (complete b)
  removed : ∃ o, (complete b).heap.node 0 = some o ∧ o.own (DynamicActive.Intrinsic.key b.field) = none ∧
      o.prototype = (holder b).prototype
  host : (complete b).sent = requests
  scriptValue : (complete b).value = .promise 7
  pending : ready (complete b).tasks ids
  arrivals : ∀ order, order.Perm ids → ∃ t, Unhandled order t

-- This is a residual-effect diagnostic. The Script can complete
-- normally, but no tested host order yields a clean final state.
def Diagnostic : Kind → Bool → List Modules.File → Prop
  | .unary,strict,files => ∃ f b, files = [f] ∧ Observed strict f b

theorem both {kind files} (ok : check files = true) : ∀ strict, Diagnostic kind strict files := by
  cases kind
  unfold check at ok
  split at ok
  · rename_i file
    cases read : script false file.source with
    | none => rw [read] at ok; cases ok
    | some pp =>
      obtain ⟨b,terms⟩ := pp
      rw [read] at ok
      have eq : terms = operands := of_decide_eq_true ok
      subst terms
      intro strict
      exact ⟨file,b,rfl,parsed read strict,executed strict b,gone b,rfl,rfl,allocated,issue_order⟩
  · cases ok

end JsProof.Test262.DynamicUnary
