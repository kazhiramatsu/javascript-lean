import Test262TemporalOverflowSyntax

/-!
GetOptionsObject and GetTemporalOverflowOption in the unmodified
realm. A named zone requires two earlier reads for from and with,
including the prototype search on an absent field. Addition and
subtraction have no such reads. Equality is over UTF-16 code units.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

open Objects.Temporal.Options (Field ascii)
open TemporalOptions (Visible)

structure Env (r : Realm) (s : Site) (w : World S) : Prop where
  live : Live r s w
  fields : Clean r w
  options : TemporalOptions.Clean r w

theorem Env.later (h : Env r s w) (e : w.extendsHeap t) : Env r s t :=
  ⟨h.live.preserved e,h.fields.preserved e,h.options.preserved e⟩

def request : TemporalOptions.Request := ⟨.overflow,.literal⟩

def keys (s : Site) := Constrain.keys (suffix s)

inductive Reads (w : World S) (j : ObjectId) (x : Text) : List Field → Prop where
  | last : Visible w j (request.lookup x) .overflow →
      request.lookup x .overflow = some x →
      Options.read false x .overflow = .outOfRange → Reads w j x [.overflow]
  | more {f fs} : Visible w j (request.lookup x) f →
      request.lookup x f = none → Reads w j x fs → Reads w j x (f::fs)

theorem reads (s : Site) (ok : rejected x = true)
    (seen : ∀ f, Visible w j (request.lookup x) f) : Reads w j x (keys s) := by
  have stop := Reads.last (seen .overflow) rfl (of_decide_eq_true ok)
  unfold keys
  cases suffix s
  · exact stop
  · exact .more (seen .disambiguation) rfl (.more (seen .offset) rfl stop)

theorem Reads.failed {ks} (h : Reads w j x ks) :
    Options.read false x .overflow = .outOfRange ∧
    Visible w j (request.lookup x) .overflow := by
  induction h with
  | last seen _ bad => exact ⟨bad,seen⟩
  | more _ _ _ ih => exact ih

theorem Reads.invalid {ks} (h : Reads w j x ks) :
    x ≠ ascii "constrain" ∧ x ≠ ascii "reject" := by
  have no := h.failed.1
  constructor <;> intro eq <;> rw [eq] at no <;> cases no

structure RejectedAt (r : Realm) (s : Site) (x : Text) (w : World S) (j : ObjectId)
    (t : World S) : Prop where
  options : Options.parameter .optional (.object j) = .normal (.object j)
  read : Reads w j x (keys s)
  raised : TemporalInvalid.Caught r w t

theorem rejectAt (env : Env r s w) (bad : rejected x = true)
    (node : w.heap.node j = some (request.bag r x)) :
    ∃ t, RejectedAt r s x w j t ∧ w.extendsHeap t := by
  have vis := TemporalOptions.visible env.options node
  obtain ⟨_,raised,ext⟩ := TemporalInvalid.caught env.live
  exact ⟨_,⟨rfl,reads s bad vis,raised⟩,ext⟩

end JsProof.Test262.TemporalOverflow
