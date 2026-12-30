import ObjectIntlResultTable

/-!
Order assertions compare the first successful strict-equality results
returned by indexOf. A deleted optional row preserves all earlier ordered
pairs if none of the requested names is deleted. Reordering or repeating a
requested name cannot be hidden by this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text Number)
open Enumerate (spelling FirstSpelling ContainsAt element)

def matchRows : Names → Names → Bool
  | _,[] => true
  | [],_::_ => false
  | k::xs,w::ys => if k = w then matchRows xs ys else matchRows xs (w::ys)

inductive Selection : Names → Names → Prop where
  | done : Selection ks []
  | skip : Selection ks ws → Selection (k::ks) ws
  | take : Selection ks ws → Selection (k::ks) (k::ws)

variable {ks ws : Names} {a : Object}

theorem selects (ok : matchRows ks ws = true) : Selection ks ws := by
  induction ks generalizing ws with
  | nil => cases ws with
    | nil => exact .done
    | cons => cases ok
  | cons k ks ih =>
    cases ws with
    | nil => exact .done
    | cons w ws =>
      rw [matchRows] at ok
      split at ok
      next hit => subst w; exact .take (ih ok)
      next => exact .skip (ih ok)

theorem Selection.survives (s : Selection ks ws) (f : Text → Bool)
    (keep : ∀ name ∈ ws, f name = true) : Selection (ks.filter f) ws := by
  induction s with
  | done => exact .done
  | @skip xs ys k step ih =>
    rw [List.filter_cons]
    split
    · exact .skip (ih keep)
    · exact ih keep
  | @take xs ys k step ih =>
    rw [List.filter_cons,ite_eq_left (keep _ (.head _))]
    exact .take (ih (fun x m => keep x (.tail _ m)))

/-- The next successful probe is beyond all preceding probes. Each
    stored observation includes the descriptor seen at every earlier
    index and the failed comparison against that particular needle. -/
inductive Hits (a : Object) : Nat → Names → Prop where
  | stop : Hits a lo []
  | seen : lo ≤ n → n < Arrays.maxLength → ContainsAt a k n →
      Hits a (n+1) more → Hits a lo (k::more)

def View (a : Object) (lo : Nat) (ks : Names) : Prop :=
  ∀ k ∈ ks, ∀ n, FirstSpelling k (ks.map spelling) n →
    lo + n < Arrays.maxLength ∧ ContainsAt a k (lo+n)

theorem View.tail {lo x} (view : View a lo (x::ks)) (unique : (x::ks).Nodup) :
    View a (lo+1) ks := by
  intro k mem n found
  have ne : spelling x ≠ spelling k := by
    intro same
    have hit : x = k := by cases same; rfl
    exact (List.nodup_cons.mp unique).1 (hit.symm ▸ mem)
  have longer : FirstSpelling k ((x::ks).map spelling) (n+1) := by
    refine ⟨Nat.succ_lt_succ found.1,found.2.1,?_⟩
    intro j lt
    cases j with
    | zero => exact ⟨_,rfl,decide_eq_false ne⟩
    | succ j => exact found.2.2 j (Nat.lt_of_succ_lt_succ lt)
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact view _ (.tail _ mem) _ longer

theorem Hits.lower {start later} (ok : Hits a later ks) (le : start ≤ later) :
    Hits a start ks := by
  cases ok with
  | stop => exact .stop
  | seen e small hit next => exact .seen (Nat.le_trans le e) small hit next

theorem Selection.hits {lo} (s : Selection ks ws) (unique : ks.Nodup)
    (view : View a lo ks) : Hits a lo ws := by
  induction s generalizing lo with
  | done => exact .stop
  | skip _ ih =>
    exact (ih (List.nodup_cons.mp unique).2 (view.tail unique)).lower (Nat.le_succ lo)
  | take _ ih =>
    obtain ⟨limit,hit⟩ := view _ (.head _) 0 ⟨Nat.zero_lt_succ _,rfl,by intro j lt; cases lt⟩
    exact .seen (Nat.le_refl _) limit hit (ih (List.nodup_cons.mp unique).2 (view.tail unique))

theorem view_created {S : Type} {f : Arrays.Factory S} {h t : Heap S} {i : ObjectId}
    (made : Enumerate.Created f h (ks.map spelling) i t) :
    ∃ a, t.node i = some a ∧ Arrays.lengthOf a = some (ks.length,true) ∧ View a 0 ks := by
  obtain ⟨array,node,_,len,_⟩ := made.length
  rw [List.length_map] at len
  refine ⟨array,node,len,?_⟩
  intro k _ n found
  rw [Nat.zero_add]
  have limit := Nat.lt_of_lt_of_le found.1 made.bounded
  obtain ⟨a,na,lookup⟩ := made.index n limit
  rw [node] at na
  cases na
  rw [found.2.1] at lookup
  refine ⟨limit,lookup,Enumerate.above_failure limit,?_⟩
  intro j prior
  obtain ⟨v,got,no⟩ := found.2.2 j prior
  obtain ⟨b,nb,look⟩ := made.index j (Nat.lt_trans prior limit)
  rw [node] at nb
  cases nb
  rw [got] at look
  exact ⟨v,look,no⟩

/-- The program first calls indexOf("locale") and then makes two calls
    per iteration, even when the left operand was also just compared. -/
inductive Loop (a : Object) : Text → Names → Prop where
  | done : Loop a k []
  | next : ContainsAt a k i → ContainsAt a q j →
      (Number.ofNat i).lt (.ofNat j) = true → Loop a q rest → Loop a k (q::rest)

theorem Hits.test {lo k} (hits : Hits a lo (k::ws)) :
    (∃ n, ContainsAt a k n) ∧ Loop a k ws := by
  induction ws generalizing lo k with
  | nil =>
    cases hits with
    | seen _ _ hit _ => exact ⟨⟨_,hit⟩,.done⟩
  | cons w ws ih =>
    cases hits with
    | seen _ small hit tail =>
      have more := (ih tail).2
      cases tail with
      | seen later size read _ =>
        refine ⟨⟨_,hit⟩,.next hit read ?_ more⟩
        rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt small) (by decide))
           (Nat.le_trans (Nat.le_of_lt size) (by decide))]
        exact decide_eq_true later

end JsProof.Objects.Intl.ResultTable
