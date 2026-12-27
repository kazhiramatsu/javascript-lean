import Test262DynamicCoveredRead
import Test262DynamicUnaryDelivery

/-!
A normal Script result can coexist with three unhandled rejections.
The refusal policy only accepts the empty string with empty attributes.
Any permutation of the host replies preserves their distinct identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCovered
open Values
open DynamicActive (Tasks Request prepare deliver)
open DynamicUnary (ready error reply any_order)

def ids : List Nat := [0,1,2]
def path (_ : Nat) : Text := []
def requests : List Request := ids.map fun id => ⟨id,.literal [],[],[]⟩

def pending (s : Tasks) (i : Nat) : Bool :=
  match s.lookup i with
  | some (.pending []) => true
  | _ => false

theorem available : ready final.sent.tasks ids := by
  intro i member
  have all : ids.all (pending final.sent.tasks) = true := rfl
  have ok := (checked_all _ _).mp all i member
  unfold pending at ok
  split at ok
  · assumption
  · cases ok

theorem separate {i j : Nat} (ne : i ≠ j) : error i ≠ error j := by
  intro eq
  exact ne (Nat.succ.inj (Async.Value.object.inj (Async.Outcome.rejected.inj eq)))

structure Unhandled (order : List Nat) (t : Tasks) : Prop where
  arrivals : order.Perm ids
  delivered : deliver final.sent.tasks (order.map (reply path)) = some t
  settled : ∀ i ∈ ids, t.lookup i = some (.settled (error i))
  events : t.unhandled = order.reverse
  count : t.unhandled.length = 3
  queue : t.queue = []
  fresh : t.fresh = 3

theorem all_orders (order : List Nat) (h : order.Perm ids) : ∃ t, Unhandled order t := by
  obtain ⟨t,done,seen,all,count⟩ := any_order path available (by decide) order h
  exact ⟨t,h,done,all,seen.events.trans (List.append_nil _),count,seen.queue,seen.fresh⟩

theorem no_clean {order t} (h : Unhandled order t) : t.unhandled ≠ [] := by
  intro unexpected
  have count := h.count
  rw [unexpected] at count
  cases count

-- The final statement is an assertion call returning undefined, not a
-- promise returned by the earlier import or one of the arrow callbacks.
def result (ps : List Probe) : Option (Datum × Context) := do
  let (seen,t) ← execute {} ps
  guard (!seen.isEmpty)
  pure (.undef,t)

inductive Kind where
  | covered

def check : List Modules.File → Bool
  | [file] => (script false file.source).any (fun ps => decide (ps = expected))
  | _ => false

structure Observed (strict : Bool) (file : Modules.File) : Prop where
  syntaxOk : Parsed strict file.source
  trace : Traced
  scriptResult : result expected = some (.undef,final)
  issued : final.sent.requests = requests
  policy : prepare .onlyEmpty final.sent.requests = some (ids.map (reply path))
  quiet : final.sent.tasks.queue = [] ∧ final.sent.tasks.unhandled = []
  promises : ready final.sent.tasks ids
  allDeliveries : ∀ order, order.Perm ids → ∃ t, Unhandled order t

def Diagnostic : Kind → Bool → List Modules.File → Prop
  | .covered,strict,files => ∃ file, files = [file] ∧ Observed strict file

theorem both {kind files} (ok : check files = true) : ∀ strict, Diagnostic kind strict files := by
  cases kind
  unfold check at ok
  split at ok
  · rename_i file
    cases read : script false file.source with
    | none => rw [read] at ok; cases ok
    | some ps =>
      rw [read] at ok
      have eq : ps = expected := of_decide_eq_true ok
      subst ps
      exact fun strict => ⟨file,rfl,parsed read strict,traced,rfl,rfl,rfl,
        ⟨rfl,rfl⟩,available,all_orders⟩
  · cases ok

end JsProof.Test262.DynamicCovered
