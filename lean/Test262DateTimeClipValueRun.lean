import Test262DateTimeClipValueNumber

/-!
Each row allocates a new Date. Value observations keep the heap, and a
RangeError path constructs and catches the exception in that same realm.
The next declaration starts with all earlier instances still present.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTimeClipValue
open Objects Objects.Dates Values
open DateISORealm (realm range)
open DateFields (result number Numbered)

inductive Expect where
  | value (x : DateFields.Term)
  | error (rangeError : Bool)
  deriving Repr, Lean.ToExpr

structure Row where
  input : Input
  expected : Expect
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def compare : Expect → Epoch → Bool
  | .value x,e => (number x).any fun n => (result e).sameValue n
  | .error rangeError,.invalid => rangeError
  | .error _,.finite _ => false

inductive Observed (w : World Unit) (i : ObjectId) : Expect → Epoch → World Unit → Prop where
  | value : DateValueSlot.ValueRead realm 18 w i e →
      e.value = .primitive (.number (result e)) →
      Numbered x n → (result e).sameValue n = true → Observed w i (.value x) e w
  | error : DateISORealm.Resolves w i → ISO.Steps w (.object i) .rangeError →
      DateRealm.Caught range w t → w.extendsHeap t → Observed w i (.error true) .invalid t

theorem observed {w i e x} (pre : Ready w) (obj : DateRealm.Holds realm w i e)
    (ok : compare x e = true) : ∃ t, Observed w i x e t ∧ Ready t := by
  cases x with
  | value x =>
    change (number x).any (fun n => (result e).sameValue n) = true at ok
    cases lit : number x with
    | none => rw [lit] at ok; cases ok
    | some n =>
      rw [lit] at ok
      exact ⟨_,.value (pre.value obj) (by cases e <;> rfl) (DateFields.numbered lit) ok,pre⟩
  | error b =>
    cases e with
    | finite => cases ok
    | invalid =>
      change b = true at ok
      cases ok
      obtain ⟨t,thrown,ext⟩ := DateRealm.caught pre.base.exception
      exact ⟨t,.error (pre.base.bound obj)
        (ISO.sound (ISO.present obj.slot)) thrown ext,pre.keep ext⟩

def Row.ok (row : Row) := (eval row.input).any fun n => compare row.expected (TimeClip.run n)
def check (p : Program) := p.all Row.ok

inductive Runs : World Unit → Program → World Unit → Prop where
  | done : Runs w [] w
  | more : Argument w row.input n → TimeClip.Clips n e →
      DateRealm.Created realm w e i u → Observed u i row.expected e t →
      Runs t rest last → Runs w (row :: rest) last

theorem runs {w p} (pre : Ready w) (ok : check p = true) : ∃ t, Runs w p t := by
  induction p generalizing w with
  | nil => exact ⟨_,.done⟩
  | cons row rest ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨rowOk,tail⟩ := ok
    unfold Row.ok at rowOk
    cases got : eval row.input with
    | none => rw [got] at rowOk; cases rowOk
    | some n =>
      rw [got] at rowOk
      obtain ⟨_,_,made⟩ := DateRealm.create pre.base.base (TimeClip.valid n)
      obtain ⟨_,seen,next⟩ := observed (x := row.expected)
        (pre.keep made.extendsOld) made.holds rowOk
      obtain ⟨t,run⟩ := ih next tail
      exact ⟨t,.more (argument pre got) (TimeClip.clips n) made seen run⟩

def Verified (p : Program) := ∃ t, Runs initial p t

theorem verified {p} (ok : check p = true) : Verified p := runs ready ok

end JsProof.Test262.DateTimeClipValue
