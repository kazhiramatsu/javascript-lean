import Test262TemporalLunarUpdateEntries

/-!
Each destructured bag is used as the actual argument of from. All rows
start a new chain of intermediate dates in the current extended world.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMerge (Calendars put)
open TemporalDistance (Live)

variable {r : Host} {S : Type} {w t : World S} {xs : List Row}
  {i : ObjectId} {q : Program} {x : Row}

def shape (p : Params) (x : Row) :=
  TagOrder.ordinary (fields p x) && decide (x.utc = (p.kind == .zoned)) &&
    decide (x.start.day.isNone = (p.kind == .yearMonth))

def checkRow (p : Params) (actions : List Action) (x : Row) :=
  match createDate p.system p.kind x.start with
  | none => false
  | some a => shape p x && (payload p.kind a).valid && all p a a actions

def Start (strict : Bool) (r : Host) (q : Program) (x : Row)
    (i : ObjectId) (w t : World S) :=
  let p := q.params
  ∃ a j u, shape p x ∧ allRead w.heap i (fields p x) ∧
    TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory ∧
    Resolved (x.start.prepare p.system.eras p.kind) p.system p.kind a ∧
    Reading p a (payload p.kind a) (read p a) ∧
    Built r w p.kind a j u ∧ Steps r p a j u (put (fun _ => none) j p.system) a j q.actions t

theorem start (strict : Bool) (live : Live r q.params w)
    (node : w.heap.node i = some (bag r (fields q.params x)))
    (ok : checkRow q.params q.actions x) :
    ∃ t, Start strict r q x i w t ∧ w.extendsHeap t := by
  unfold checkRow at ok
  cases hc : createDate q.params.system q.params.kind x.start with
  | none => rw [hc] at ok; cases ok
  | some a =>
    rw [hc] at ok
    dsimp only at ok
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    have h := ok.1.1
    rw [shape,Bool.and_eq_true,Bool.and_eq_true] at h
    have stored := (Civil.created hc).2
    obtain ⟨j,u,made,ex⟩ := build r w ok.1.2
    have original := assigned q.params (fun _ => none) made
    obtain ⟨t,steps,kept⟩ := run (live.keep ex) original original ok.2
    exact ⟨t,⟨a,j,u,ok.1.1,readAll node h.1.1,live.before.fields.live.lookup strict,stored,
      reads stored _ rfl,made,steps⟩,World.append ex kept⟩

inductive Visits (strict : Bool) (r : Host) (q : Program) :
    World S → List Row → ObjectId → World S → Prop where
  | done {w : World S} {i : ObjectId} : Visits strict r q w [] i w
  | next {w u t : World S} {x : Row} {xs : List Row} {i : ObjectId} :
    Start strict r q x i w u → Visits strict r q u xs (i+1) t → Visits strict r q w (x::xs) i t

theorem visit (strict : Bool) (live : Live r q.params w)
    (table : Present q.params r w.heap xs i)
    (ok : xs.all (checkRow q.params q.actions)) :
    ∃ t, Visits strict r q w xs i t ∧ w.extendsHeap t := by
  induction xs generalizing w i with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases table with
    | more head rest =>
      obtain ⟨u,step,kept⟩ := start strict live head ok.1
      obtain ⟨t,tail,pres⟩ := ih (live.keep kept)
        (rest.keep fun j o node => (kept.2 j o node).1) ok.2
      exact ⟨t,.next step tail,World.append kept pres⟩

def check (q : Program) :=
  allowed q.params.system && !q.rows.isEmpty && decide (q.rows.length ≤ Arrays.maxLength) &&
    TagOrder.ordinary (entries q.rows 0) && q.rows.all (checkRow q.params q.actions)

def Executed (strict : Bool) (r : Host) (q : Program) (w t : World S) :=
  ∃ u, ObjectEntries q.params r q.rows w u ∧
    Visits strict r q u q.rows w.heap.nodes.length t ∧ w.extendsHeap t

def Verified (strict : Bool) (q : Program) :=
  allowed q.params.system = true ∧ q.rows.isEmpty = false ∧
  ∀ (S : Type) (r : Host) (w : World S),
    Live r q.params w → ∃ t, Executed strict r q w t

theorem verified (ok : check q) (strict : Bool) : Verified strict q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1,ok.1.1.1.2,?_⟩
  intro S r w live
  obtain ⟨u,table⟩ := objectEntries q.params r w ok.1.2 ok.1.1.2
  obtain ⟨t,steps,kept⟩ := visit (q := q) strict (live.keep table.kept) table.inner ok.2
  exact ⟨t,u,table,steps,World.append table.kept kept⟩

theorem realized {strict : Bool} (ok : Verified strict q) :
    ∃ r, ∃ w t : World Unit, Live r q.params w ∧ Executed strict r q w t := by
  have live := TemporalDistance.Example.live q.params
  obtain ⟨t,steps⟩ := ok.2.2 _ _ _ live
  exact ⟨_,_,t,live,steps⟩

end JsProof.Test262.TemporalLunarUpdate
