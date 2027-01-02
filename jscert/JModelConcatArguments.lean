import JModelArraySource
import Test262ArrayConcatItems

/-!
An escaped arguments object survives up to two concat calls. Between them
only its descriptor and the temporary receiver are changed. A throwing
getter carries a separate abrupt result and rules out later reads.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.ConcatArguments
open Test262 ArraySegment
open Test262.ArrayConcatItems
open IteratorCells (Memory literal)
open IteratorCells.Id (control source)
open ArrayThis (checkedField checked_get)
open GeneratorMeta (flag key)
open IteratorMutate (setValue assigned)
variable {p : ArrayConcatItems.Program} {h z : Memory}

def edit (p : ArrayConcatItems.Program) : Part Memory :=
  gate (fun _ => decide (p.values.length ≤ Objects.Arrays.maxLength))
    (fun _ => p.values.length ≤ Objects.Arrays.maxLength) (fun ok => of_decide_eq_true ok) <|
  thenNext (update (fun h => p.change.edit h) (fun h t => p.change.Edited h t)
    (fun ok => edited ok)) <|
  gate (fun h => checkedField h symbolCtor (key "isConcatSpreadable") (.symbol spread))
    (fun h => Reads h symbolCtor (key "isConcatSpreadable") (.symbol spread))
    (fun ok => checked_get ok) <|
  thenNext (update (fun h => setValue h control spreadKey (flag true))
    (fun h t => Objects.Set IteratorCells.invoke h control spreadKey (flag true)
      (.object control) h.nodes.length (.normal true,t)) (fun ok => assigned ok)) <|
  gate (fun h => checkedField h control spreadKey (flag true))
    (fun h => Objects.ArrayConcat.spreadable ops h control = some (.normal true,h))
    (fun ok => spreadable ok) <|
  gate p.coherent p.Coherent (fun ok => synchronized ok) skip

theorem activated :
    (edit p).seen p.begin h ↔ p.Start h := by
  constructor
  · rintro ⟨fit,u,c,s,t,w,a,b,rfl⟩
    exact ⟨fit,⟨u,c,s,w⟩,a,b⟩
  · rintro ⟨fit,⟨u,c,s,w⟩,a,b⟩
    exact ⟨fit,u,c,s,h,w,a,b,rfl⟩

def test (c : Check) : Part Memory :=
  update (fun h => c.run h) (fun h => c.Holds h) (fun ok => result ok)

def reset : Part Memory :=
  update (fun h => some (h.setNode source (literal [])))
    (fun h u => h.setNode source (literal []) = u) (fun ok => Option.some.inj ok)

def observe (p : ArrayConcatItems.Program) : Tail → Part Memory
  | .thrown => update raising Raised (fun ok => raised ok)
  | .compare first none => test first
  | .compare first (some (n,second)) =>
    thenNext (test first) <|
    thenNext (update (fun h => Definition.apply h (.length n))
      (fun h => Definition.Applied h (.length n)) (fun ok => applied ok)) <|
    gate p.coherent p.Coherent (fun ok => synchronized ok) (thenNext reset (test second))

theorem observed_iff {tail} :
    (observe p tail).seen h z ↔ p.Observed h z tail := by
  cases tail with
  | thrown => rfl
  | compare first more =>
    cases more with
    | none => rfl
    | some pair =>
      obtain ⟨n,second⟩ := pair
      constructor
      · rintro ⟨u,a,v,b,c,_,rfl,d⟩
        exact ⟨u,v,a,b,c,d⟩
      · rintro ⟨u,v,a,b,c,d⟩
        exact ⟨u,a,v,b,c,_,rfl,d⟩

theorem observed_run {tail} :
    (observe p tail).run h = p.observe h tail := by
  cases tail with
  | thrown => rfl
  | compare first more =>
    cases more with
    | none => rfl
    | some pair => cases pair; rfl

def program (p : ArrayConcatItems.Program) :=
  thenNext (edit p) (observe p p.tail)

theorem observations :
    (program p).seen p.begin z ↔ p.Completed z := by
  exact exists_congr fun _ => and_congr activated observed_iff

theorem trace :
    Trace (program p) p.begin z ↔ p.run = some z := by
  rw [trace_iff]
  change (p.start >>= (observe p p.tail).run) = some z ↔ _
  rw [ArrayConcatItems.Program.run]
  cases p.start with
  | none => rfl
  | some t => exact iff_of_eq (congrArg (· = some z) (observed_run (p := p) (h := t)))

theorem cut_at_call {i} (ran : Trace (program p) p.begin z)
    (cut : p.change.cuts i = true) (lt : i < p.values.length) (strict : Bool) :
    ∃ t o v, Trace (edit p) p.begin t ∧ Trace (observe p p.tail) t z ∧
      t.node control = some o ∧ Objects.Arguments.atIndex p.values i = some v ∧
      (Objects.Arguments.Binding.mk v (p.link strict i)).sync
        (o.own (Objects.Assign.indexKey i)) = ⟨v,false⟩ := by
  obtain ⟨t,left,right⟩ := continue_iff.mp ran
  obtain ⟨o,v,slot,index,sync⟩ := detached (activated.mp left.retains).2.2.2 cut lt strict
  exact ⟨t,o,v,left,right,slot,index,sync⟩

theorem replay {label} (p : ArrayConcatItems.Program) (ok : verify label p = true) :
    Replay (some p.begin) (program p) := by
  have yes : p.run.isSome = true := (Bool.and_eq_true_iff.mp ok).2
  cases hit : p.run with
  | none => rw [hit] at yes; cases yes
  | some t =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {label : ArrayConcatItems.Profile}
    {mode : Bool} {src : String} :
    Pass label mode src ↔ label.eligible mode ∧
      Accepted sys s lexAll parse mode src (fun p =>
        p.profile = some label ∧
        (∀ strict, label.eligible strict → (strict || p.directive) = true → p.formals.Nodup) ∧
        ∃ z, (program p).seen p.begin z) := by
  rw [accepted_iff]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun _ => observations.symm

end JsProof.JSCert.Registered.ConcatArguments
