import FlowClassSearchPrepare

/-! A scan records exactly the visited keys and returns on the heap of the
    last operation. Exhausting the budget at a live index blocks the trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.IndexSearch
open Objects
open Objects.ArraySearch (Request Ops Query Method Trail Offset)
open ObjectEffect (Code next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

abbrev Walk (S Q R : Type) := Plan (Heap S) Q R (Trail S)

def report (result : Objects.Completion (Option Nat)) (ks : List Nat) : Walk S Q R :=
  .read fun h => .done ⟨result,h,ks⟩

def scan (m : Methods S Q R) (q : Query S) (p : Nat) : Nat → Walk S Q R
  | 0 =>
    if p < q.window.count then .blocked "array search budget"
    else report (.normal none) []
  | n+1 =>
    if p < q.window.count then
      let i := q.window.index p
      (probe m q.method q.receiver i).bind fun observed =>
        match q.stop p observed with
        | some result => report result [i]
        | none => (scan m q (p+1) n).bind fun rest => .done (rest.prepend i)
    else report (.normal none) []

def receipt (t : Trail S) : Trail S × Heap S := (t,t.heap)

theorem report_iff (result ks) :
    Implements sys (report result ks) (fun h => some (receipt ⟨result,h,ks⟩)) := by
  intro h out t
  rw [report,Runs.read_iff]
  exact Implements.done (Trail.mk result h ks)

theorem recorded {c : Walk S Q R} {f : Heap S → Option (Trail S)}
    (ok : Implements sys c (fun s => (f s).map receipt)) (i : Nat) :
    Implements sys (c.bind fun rest => .done (rest.prepend i))
      (fun s => ((f s).map (Trail.prepend i)).map receipt) := by
  intro h a t
  have tail : ∀ x : Trail S, Implements sys (.done (x.prepend i))
      (fun u => some (x.prepend i,u)) := fun x => Implements.done _
  rw [ok.bind tail,Effect.sequence]
  dsimp only
  cases f h <;> rfl

theorem scan_iff (q : Query S) (ok : Models sys m q.ops) (p n : Nat) :
    Implements sys (scan m q p n) (fun h => (q.scan h p n).map receipt) := by
  induction n generalizing p with
  | zero =>
    intro h a t
    dsimp only
    rw [scan,ArraySearch.Query.scan]
    by_cases live : p < q.window.count
    · rw [ite_eq_left live,ite_eq_left live]
      exact Implements.blocked _
    · rw [ite_eq_right live,ite_eq_right live]
      exact report_iff _ _
  | succ n ih =>
    let i := q.window.index p
    let k := fun observed =>
      match q.stop p observed with
      | some result => report result [i]
      | none => (scan m q (p+1) n).bind fun rest => .done (rest.prepend i)
    let f := fun observed (u : Heap S) =>
      (match q.stop p observed with
       | some result => some (Trail.mk result u [i])
       | none => (q.scan u (p+1) n).map (Trail.prepend i)).map receipt
    have tail : ∀ x, Implements sys (k x) (f x) := by
      intro x h a t
      dsimp only [k,f]
      cases q.stop p x
      · exact recorded (ih (p+1)) i
      · exact report_iff _ _
    intro h a t
    dsimp only
    rw [scan,ArraySearch.Query.scan]
    by_cases live : p < q.window.count
    · rw [ite_eq_left live,ite_eq_left live]
      have first : Implements sys (probe m q.method q.receiver i)
          (fun u => q.atPosition u p) := probe_iff ok _ _ _
      change Runs sys (Plan.bind _ k) h a t ↔ _
      rw [first.bind tail,Effect.sequence]
      dsimp only
      cases q.atPosition h p with
      | none => rfl
      | some x => cases x; rfl
    · rw [ite_eq_right live,ite_eq_right live]
      exact report_iff _ _

end JsProof.Flow.IndexSearch
