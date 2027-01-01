import JSiteSign

/-!
The forward signatures are not assumed injective. The checked left inverse
gives a common domain when two assignments match the *same* stored node.
This includes overloads of arity zero vs one, polymorphic Some and pairs,
and the representation-preserving views of ordinary source syntax.
-/
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

theorem signature_unique {k ts us a b t}
    (l : Signature k ts a) (r : Signature k us b) (vl : View a t) (vr : View b t)
    (node : route k ts.length = some (k, ts.length, "node"))
    (width : ts.length = us.length) : ts = us := by
  have node' : route k us.length = some (k, us.length, "node") := width ▸ node
  have eq := ((checked l node).view vl).read
  rw [width, ((checked r node').view vr).read] at eq
  exact (Option.some.inj eq).symm

structure Across (ts : List Ty) (xs : List T) : Prop where
  width : xs.length = ts.length
  clean : xs.all T.ok = true
  project : ∀ {i : Nat} {s : Ty} {x : T}, ts[i]? = some s → xs[i]? = some x → Rep s x

variable {a b s t : Ty} {x y : T} {k : String} {ts : List Ty} {xs : List T}

theorem Across.empty : Across [] [] := by
  refine ⟨rfl,rfl,?_⟩
  intro _ _ _ h
  simp at h

theorem Across.cons (h : Rep a x) (tail : Across ts xs) :
    Across (a :: ts) (x :: xs) := by
  refine ⟨by simp [tail.width],by simp [tail.clean,h.clean],?_⟩
  intro i _ _ ty val
  cases i with
  | zero => simp at ty val; cases ty; cases val; exact h
  | succ i => exact tail.project ty val

theorem node_rep (sig : Signature k ts s) (view : View s t)
    (r : route k ts.length = some (k,ts.length,"node")) (args : Across ts xs) :
    Rep t (.node k xs) := by
  have shape := (checked sig r).view view
  apply rep_iff.mpr
  refine ⟨by simpa [T.ok] using args.clean, shape.form xs args.width, ?_⟩
  have layout := shape.layout
  have len := args.width
  intro a v e
  cases e with
  | operand sig' view' _ width ty val =>
    have eq := signature_unique sig sig' view view' r (len.symm.trans width.symm)
    rw [← eq] at ty
    exact args.project ty val
  | item | retState | retValue | abrupt | outState | outResult => exact False.elim layout
  | first =>
    simp only [Layout] at layout
    subst ts
    exact args.project (i:=0) rfl rfl
  | second =>
    simp only [Layout] at layout
    subst ts
    exact args.project (i:=1) rfl rfl
  | inSome =>
    simp only [Layout] at layout
    rcases layout with rfl | rfl
    · contradiction
    · exact args.project (i:=0) rfl rfl

theorem option_none : Rep (.opt a) absent :=
  node_rep (.group1 .None_0) .same r69 .empty

theorem option_some (h : Rep a x) : Rep (.opt a) (present x) :=
  node_rep (.group1 .Some_1) .same r70 (.cons h .empty)

theorem cons_rep (h : Rep a x) (tail : Rep (.seq a) (ls xs)) : Rep (.seq a) (ls (x :: xs)) := by
  apply list_rep
  intro y pos
  rcases List.mem_cons.mp pos with rfl | t
  · exact h
  · exact tail.child (.item t)

end JsProof.JSCert.Typed.SiteModel
