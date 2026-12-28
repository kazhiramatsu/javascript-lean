import Test262TemporalIncrementData

/-!
When relativeTo is initialized by a constructor expression, allocate the containing object first. Retain its identity, both data properties and the original ISO date across successive calls.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S}
  {i j d : ObjectId} {p : Program} {l : Layout} {f : Options.Field} {o : Object}
  {v : Objects.Value} {x : Number} {s : Text}

/-- i and d are consulted only for the two-property spread. -/
def Table (r : Realm) (w : World S) (l : Layout) (i d : ObjectId) : Prop :=
  match l with
  | .spread s _ => i ≠ d ∧ w.heap.node i = some (shared r s d) ∧ Ready r w .date d
  | _ => True

theorem Table.preserved (h : Table r w l i d) (e : w.extendsHeap t) : Table r t l i d := by
  cases l with
  | direct | smallest => trivial
  | spread => exact ⟨h.1,(e.2 _ _ h.2.1).1,h.2.2.preserved e⟩

def Built (r : Realm) (w : World S) (l : Layout) (i d : ObjectId) (t : World S) : Prop :=
  match l with
  | .spread s input =>
    let u := w.push (plain r) none
    ∃ a b, w.heap.node i = none ∧ i = w.heap.nodes.length ∧
      Defines u i .smallestUnit (.primitive (.text s)) a ∧
      TemporalInvalid.New r a input d b ∧
      Defines b i .relativeTo (.object d) t
  | _ => w = t

theorem build (w : World S) (r : Realm) (ok : Checked p) :
    ∃ i d t, Built r w p.layout i d t ∧ Table r t p.layout i d ∧ w.extendsHeap t := by
  have permitted := ok.layout
  unfold Program.permits at permitted
  cases eq : p.layout with
  | direct | smallest => exact ⟨0,0,w,rfl,True.intro,World.unchanged w⟩
  | spread s input =>
    rw [eq] at permitted
    have valid : TemporalInvalid.appropriate .date input = true := (Bool.and_eq_true _ _).mp permitted |>.2
    let i := w.heap.nodes.length
    let u := w.push (plain r) none
    let a := replace u i (small r s)
    obtain ⟨fresh,base,_,wu⟩ := World.push_state w (plain r) none
    have na : a.heap.node i = some (small r s) := define_at base _
    obtain ⟨d,b,made,date,ab⟩ := TemporalInvalid.new_value r a valid
    have prior : a.heap.node d = none := by
      obtain ⟨_,_,_,_,created⟩ := made
      exact created.2.1
    have diff : i ≠ d := fun h => by rw [← h,na] at prior; cases prior
    have nb := (ab.2 _ _ na).1
    let t := replace b i (shared r s d)
    have wb := World.append (frame fresh wu (small r s)) ab
    refine ⟨i,d,t,⟨a,b,fresh,rfl,define base rfl rfl _,made,define nb rfl rfl _⟩,
      ⟨diff,define_at nb _,?_⟩,frame fresh wb _⟩
    obtain ⟨v,slot,fam,valid',node⟩ := date
    exact ⟨v,slot,fam,valid',define_other node (Ne.symm diff) _⟩

end JsProof.Test262.TemporalIncrement
