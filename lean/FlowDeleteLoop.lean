import FlowDeleteOperator
import ObjectDeleteNames

/-!
Compile a strict delete loop over a snapshot of own property names.
Each request removes a key or catches the strict rejection. The snapshot
and the object being changed remain distinct throughout the walk.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Loop
open Objects Objects.Deletion.StrictLoop
open Values (Text)

abbrev Code (S : Type) := Flow.Plan (Objects.Heap S) Text Observation

def visit {S : Type} (i : ObjectId) (skip name : Text) : Code S Observation :=
  if name = skip then .done .skip
  else (remove true i (.string name)).bind fun
    | .normal true => .done .assigned
    | .typeError => .done .caught
    | _ => .blocked "unexpected strict delete result"

def key : Objects.Value → Option Text
  | .primitive (.text k) => some k
  | _ => none

def compile {S : Type} : List Objects.Value → Code S (List Observation)
  | [] => .done []
  | v::vs => match key v with
    | none => .blocked "not a property name"
    | some k => .request k fun x => (compile vs).bind fun xs => .done (x::xs)

variable {S : Type} {sys : Flow.System (Objects.Heap S) Text Observation}
  {i j : ObjectId} {skip name : Text} {h t u : Objects.Heap S}
  {x : Observation} {xs ys : List Observation} {vs : List Objects.Value}

theorem visit_iff :
    Flow.Runs sys (visit i skip name) h x t ↔ Visit i skip name h x t := by
  rw [visit]
  constructor
  · intro ran
    split at ran
    · rename_i same
      cases ran
      exact .skip same
    · rename_i ne
      obtain ⟨_,_,step,finish⟩ := Flow.Runs.bind_iff.mp ran
      rw [remove_exact] at step
      obtain ⟨_,hit,done⟩ := Assign.map_some step
      cases Deletion.remove_iff.mp hit with
      | missing node absent =>
        cases done; cases finish
        exact .assigned ne (.missing node absent)
      | erase node found ok =>
        cases done; cases finish
        exact .assigned ne (.erase node found ok)
      | locked node found locked =>
        cases done; cases finish
        exact .caught ne (.locked node found locked)
  · intro ok
    cases ok with
    | skip same => rw [ite_eq_left same]; exact .done
    | assigned ne step =>
      rw [ite_eq_right ne,Flow.Runs.bind_iff]
      refine ⟨.normal true,_,?_,.done⟩
      rw [remove_exact]; dsimp only; rw [Deletion.remove_iff.mpr step]; rfl
    | caught ne step =>
      rw [ite_eq_right ne,Flow.Runs.bind_iff]
      refine ⟨.typeError,_,?_,.done⟩
      rw [remove_exact]; dsimp only; rw [Deletion.remove_iff.mpr step]; rfl

def Evaluates (i : ObjectId) (skip : Text) (h : Objects.Heap S) (vs : List Objects.Value)
    (xs : List Observation) (t : Objects.Heap S) : Prop :=
  Flow.VM.Trace (visit i skip) (Flow.VM.start (compile vs) h) (Flow.VM.start (.done xs) t)

theorem is_name {v : Objects.Value} (hit : key v = some name) :
    v = .primitive (.text name) := by
  unfold key at hit
  split at hit
  · cases hit; rfl
  · cases hit

theorem evaluates_iff :
    Evaluates i skip h vs xs t ↔ Walk i skip h vs xs t := by
  rw [Evaluates,Flow.VM.execution_iff]
  induction vs generalizing h xs with
  | nil =>
    rw [compile]
    exact ⟨fun ran => by cases ran; exact .nil,fun walked => by cases walked; exact .done⟩
  | cons v vs ih =>
    constructor
    · intro ran
      rw [compile] at ran
      split at ran
      · cases ran
      · rename_i k found
        cases is_name found
        obtain ⟨_,x,u,step,tail⟩ := Flow.Runs.request_iff.mp ran
        obtain ⟨_,_,rest,done⟩ := Flow.Runs.bind_iff.mp tail
        cases done
        exact .cons (visit_iff.mp step) (ih.mp rest)
    · intro walked
      cases walked with
      | cons first rest =>
        rw [compile,key]
        exact .request trivial (visit_iff.mpr first) (Flow.Runs.bind (ih.mpr rest) .done)

variable {f : Arrays.Factory S} {ops : Compound.Property.Hooks S} {o : Object}

structure Snapshot (f : Arrays.Factory S) (ops : Compound.Property.Hooks S) (skip : Text)
    (h : Objects.Heap S) (i : ObjectId) (o : Object) (j : ObjectId) (t : Objects.Heap S)
    (xs : List Observation) (u : Objects.Heap S) : Prop where
  listed : Enumerate.run (Enumerate.ordinary f ops.calls Assign.noBox) h .names (.object i) =
    some ⟨.normal j,t,[.effect (.keys i (.normal o.ownKeys)),.array (names o) j]⟩
  created : Enumerate.Created f h (names o) j t
  distinct : j ≠ i
  start : t.node i = some o
  executed : Evaluates i skip t (names o) xs u

theorem snapshot_iff :
    Snapshot f ops skip h i o j t xs u ↔ Checked f ops skip h i o j t xs u := by
  constructor
  · intro a
    have visits := evaluates_iff.mp a.executed
    exact ⟨a.listed,a.created,a.distinct,a.start,visits,visits.runs ops⟩
  · intro a
    exact ⟨a.listed,a.created,a.distinct,a.start,evaluates_iff.mpr a.visits⟩

theorem deterministic (ops : Compound.Property.Hooks S)
    (a : Evaluates i skip h vs xs t) (b : Evaluates i skip h vs ys u) :
    xs = ys ∧ t = u :=
  Prod.mk.inj (Option.some.inj (((evaluates_iff.mp a).runs ops).symm.trans
    ((evaluates_iff.mp b).runs ops)))

theorem preserved (a : Snapshot f ops skip h i o j t xs u) :
    u.node j = t.node j ∧
    ∃ obj, u.node i = some obj ∧ obj.own (.string skip) = o.own (.string skip) :=
  ⟨(evaluates_iff.mp a.executed).frame a.distinct,
    (evaluates_iff.mp a.executed).preserved a.start⟩

end JsProof.Test262.DeleteComposition.Loop
