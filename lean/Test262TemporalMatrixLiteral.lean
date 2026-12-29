import Test262TemporalMatrixRest

/-!
Compile nested arrays in source order. Each item records both the
expression being evaluated and the value that will later be read.
Producing another item preserves all earlier items.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

structure Entry (α : Type) where
  item : α
  id : ObjectId

def Entry.cell (x : Entry α) := Objects.Value.object x.id
abbrev Eval (α β S : Type) := α → World S → Entry β → World S → Prop

inductive Make (act : Eval α β S) :
    List α → World S → List (Entry β) → World S → Prop where
  | done : Make act [] w [] w
  | step : act x w y m → Make act xs m ys t → Make act (x::xs) w (y::ys) t

def Literal (r : Host) (act : Eval α β S) (xs : List α) (w : World S)
    (ys : List (Entry β)) (i : ObjectId) (t : World S) :=
  ∃ m, Make act xs w ys m ∧ TemporalBoundary.Dense.Build r.prior m (ys.map Entry.cell) i t

variable {α β : Type} {S : Type} {act : Eval α β S} {xs : List α}
  {r : Host} {w t : World S} {keep : Entry β → World S → Prop}

def Stable (keep : Entry β → World S → Prop) :=
  ∀ x w t, keep x w → w.extendsHeap t → keep x t

def Total (act : Eval α β S) (keep : Entry β → World S → Prop) (xs : List α) (w : World S) :=
  ∀ x ∈ xs, ∀ t, w.extendsHeap t → ∃ y m, act x t y m ∧ t.extendsHeap m ∧ keep y m

theorem make (preserve : Stable keep) (total : Total act keep xs w) :
    ∃ ys t, Make act xs w ys t ∧ w.extendsHeap t ∧ ys.length = xs.length ∧
    ∀ y ∈ ys, keep y t := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,.done,World.unchanged _,rfl,fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨y,m,first,wm,held⟩ := total x (.head _) w (World.unchanged _)
    obtain ⟨ys,t,rest,mt,len,good⟩ := ih (w := m)
      (fun a mem z later => total a (.tail _ mem) z (World.append wm later))
    refine ⟨y::ys,t,.step first rest,World.append wm mt,congrArg Nat.succ len,?_⟩
    intro z mem
    cases mem with
    | head => exact preserve _ _ _ held mt
    | tail _ h => exact good _ h

theorem literal (r : Host) (preserve : Stable keep) (total : Total act keep xs w)
    (ok : xs.length ≤ Arrays.maxLength) :
    ∃ ys i t, Literal r act xs w ys i t ∧ TemporalBoundary.Dense.Table r.prior t i (ys.map Entry.cell) ∧
      w.extendsHeap t ∧ ys.length = xs.length ∧ ∀ y ∈ ys, keep y t := by
  obtain ⟨ys,m,steps,wm,len,good⟩ := make preserve total
  have short : (ys.map Entry.cell).length ≤ Arrays.maxLength := by
    rw [List.length_map,len];exact ok
  obtain ⟨i,t,build⟩ := TemporalBoundary.Dense.build r.prior m short
  exact ⟨ys,i,t,⟨m,steps,build⟩,build.2.1,World.append wm build.2.2,len,
    fun y mem => preserve _ _ _ (good y mem) build.2.2⟩

end JsProof.Test262.TemporalMatrix
